module

public import Proofs.BeeKEM.Security.LiveWaveRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave.Round

variable {U : Type} {P : Suite} {n m : Nat}

abbrev Judge (U : Type) (P : Suite) (n : Nat) := List (Response U P n) → Bool

def requests (guess : Judge U P n) : List U → Tail U P n
  | [] => fun h ↦ .stop (guess h)
  | u :: us => fun h ↦ .ask (.update u) fun z ↦
    match z with
    | .inl (.published c msg) => .ask (.challenge u c) fun key ↦
        requests guess us (h ++ [.inl (.published c msg), key])
    | other => .stop (guess (h ++ [other]))

theorem policy (guess : Judge U P n) (us : List U) : Policy (requests guess us) := by
  induction us with
  | nil => exact fun _ ↦ trivial
  | cons u us ih =>
    intro h
    refine ⟨trivial, ?_⟩
    rintro (reply | _)
    · cases reply with
      | published => exact ⟨trivial, fun _ ↦ ih _⟩
      | _ => trivial
    · trivial

theorem within (guess : Judge U P n) (us : List U) :
    ∀ h, (requests guess us h).Within (2 * us.length) := by
  induction us with
  | nil => exact fun _ ↦ trivial
  | cons u us ih =>
    rw [List.length_cons, Nat.mul_succ]
    intro h
    rintro (reply | _)
    · cases reply with
      | published => exact fun _ ↦ ih _
      | _ => trivial
    · trivial

def player (guess : Judge (Fin (m+1)) P n) :=
  Wave.player (requests guess (List.finRange (m+1)))

theorem bound (guess : Judge (Fin (m+1)) P n) :
    Game.QueryBound (player guess) (2*(m+1) + setupCost m) := by
  simpa only [player, List.length_finRange] using Wave.bound (within guess (List.finRange (m+1)))

theorem multi (I : Public.Inputs (Fin (m+1)) P) (k : Nat) (guess : Judge (Fin (m+1)) P n) :
    I.Multi k (player guess) (fun p ↦ p.tree.depth = Nat.clog 2 (m+2)) :=
  Wave.multi I k (policy _ _)

variable [DecidableEq U] (I : Public.Inputs U P) (g : Public.Group U P) (u : U)

def message : Message U P := .update u (I.patch u g.rank (g.tree u)) ((g.tree u).direct u)

def post := g.publish u (message I g u)

def address : Public.Root U P := ⟨u, g.rank, g.tree u⟩

def finalGroup (g : Public.Group U P) : List U → Public.Group U P
  | [] => g
  | a :: us => finalGroup (post I g a) us

def log (g : Public.Group U P) : List U → List (Query U)
  | [] => []
  | a :: us =>
    .update a g.rank :: .challenge a (g.count a + 1) g.rank :: log (post I g a) us

theorem count (us : List U) : challengeCount (log I g us) = us.length := by
  induction us generalizing g with
  | nil => rfl
  | cons a us ih =>
    specialize ih (post I g a)
    simp only [log, challengeCount, List.countP_cons, Query.isChallenge, Bool.false_eq_true,
      ↓reduceIte, List.length_cons, Nat.add_zero] at ih ⊢
    rw [ih]

theorem no_compromise (us : List U) (v : View) : Query.compromise u v ∉ log I g us := by
  induction us generalizing g with
  | nil => simp [log]
  | cons a us ih => simp [log, ih]

theorem unchanged (us : List U) {e : Nat} (he : e ∈ g.seen) :
    (finalGroup I g us).net.dag.past e = g.net.dag.past e := by
  induction us generalizing g with
  | nil => rfl
  | cons a us ih =>
    exact (ih (post I g a) (Finset.mem_insert_of_mem he)).trans
      ((g.unchanged a (message I g a)).past e he)

theorem lookup : (post I g u).root u (g.count u + 1) = some (address g u) := by
  let b := post I g u
  have idx : b.index u (g.count u + 1) = some g.rank := g.index_new u _
  have valid : g.rank ∈ b.seen ∧ b.author g.rank = u ∧ b.net.isUpdate g.rank = true :=
    ⟨Finset.mem_insert_self _ _, ite_eq_left rfl, by
      have msg : b.net.msg g.rank = message I g u := ite_eq_left rfl
      rw [Network.isUpdate, msg]
      rfl⟩
  have past : b.net.dag.past g.rank = g.inbox u := parents_new _ _ _
  have old : b.net.materialize (g.inbox u) = g.tree u :=
    ((g.unchanged u (message I g u)).restrict (g.sub u)).materialize
  change b.root _ _ = _
  rw [Public.Group.root, idx, Option.bind_some, ite_eq_left valid, past, old]
  rfl

structure Waiting (v : View) (t : Tree U P) (g : Public.Group U P)
    (used : Finset (U × Nat)) (us : List U) : Prop where
  distinct : us.Nodup
  same : ∀ a ∈ us, g.inbox a = v
  prior : ∀ a ∈ us, g.tree a = t
  member : ∀ a ∈ us, t.Member a
  free : ∀ a ∈ us, ∀ c, (a, c) ∉ used

variable {g u} {us : List U} {used : Finset (U × Nat)} {v : View} {t : Tree U P}

theorem Waiting.next (h : Waiting v t g used (u :: us)) :
    Waiting v t (post I g u) (insert (u, g.count u + 1) used) us := by
  obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp h.distinct
  have ne (a : U) (ha : a ∈ us) : a ≠ u := fun eq ↦ fresh (eq ▸ ha)
  have inbox (a : U) (ha : a ∈ us) : (post I g u).inbox a = g.inbox a :=
    ite_eq_right (ne a ha)
  refine ⟨distinct, fun a ha ↦ (inbox a ha).trans (h.same a (List.mem_cons_of_mem _ ha)),
    ?_, fun _ ha ↦ h.member _ (List.mem_cons_of_mem _ ha), ?_⟩
  · intro a ha
    rw [Public.Group.tree, inbox a ha]
    exact (((g.unchanged u (message I g u)).restrict (g.sub a)).materialize).trans
      (h.prior a (List.mem_cons_of_mem _ ha))
  · intro a ha c mem
    rcases Finset.mem_insert.mp mem with e | e
    · exact ne a ha (congrArg Prod.fst e)
    · exact h.free a (List.mem_cons_of_mem _ ha) c e

theorem Waiting.addressed (h : Waiting v t g used us) {a : U} (ha : a ∈ us) :
    let e := g.rank + us.idxOf a
    (finalGroup I g us).net.dag.past e = v ∧ e ∉ v ∧
      Query.update a e ∈ log I g us ∧ ∃ c, Query.challenge a c e ∈ log I g us := by
  induction us generalizing g used with
  | nil => contradiction
  | cons u us ih =>
    dsimp only
    rcases List.mem_cons.mp ha with rfl | mem
    · rw [List.idxOf_cons_self, Nat.add_zero, finalGroup, log]
      have hd := h.same a List.mem_cons_self
      have earlier := unchanged I (post I g a) us (e := g.rank) (Finset.mem_insert_self _ _)
      have past : (post I g a).net.dag.past g.rank = g.inbox a := parents_new _ _ _
      refine ⟨earlier.trans (past.trans hd), ?_, List.mem_cons_self, g.count a + 1,
        List.mem_cons_of_mem _ List.mem_cons_self⟩
      exact fun he ↦ nextId_fresh _ (g.sub a (hd.symm ▸ he))
    · have ne : u ≠ a := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (eq.symm ▸ mem)
      have rank : (post I g u).rank = g.rank + 1 := nextId_insert _
      have eq : g.rank + (u :: us).idxOf a = (post I g u).rank + us.idxOf a := by
        rw [List.idxOf_cons_ne _ ne, rank]; omega
      rw [eq, finalGroup, log]
      obtain ⟨past, outside, update, c, challenge⟩ := ih (h.next I) mem
      exact ⟨past, outside, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ update), c,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ challenge)⟩

end Proofs.BeeKEM.Security.Live.Wave.Round

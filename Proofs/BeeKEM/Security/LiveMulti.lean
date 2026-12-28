module

public import Proofs.BeeKEM.Security.LiveSingle

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

variable {U : Type} [DecidableEq U] {P : Suite} {n : Nat}

namespace Group

def rootAt (g : Group U P) (i : Nat) : Root U P :=
  ⟨g.author i, i, g.net.materialize (g.net.dag.past i)⟩

def Tracks (g : Group U P) (roots : Root U P → Prop) : Prop :=
  ∀ i ∈ g.seen, g.net.isUpdate i = true → roots (g.rootAt i)

variable {g : Group U P} {roots : Root U P → Prop}

theorem rootAt_old (u : U) (msg : Message U P) {i : Nat} (hi : i ∈ g.seen) :
    (g.publish u msg).rootAt i = g.rootAt i := by
  have stable := g.unchanged u msg
  change Root.mk (if i = g.rank then u else g.author i) i
    ((g.network u msg).materialize ((g.network u msg).dag.past i)) = _
  rw [ite_eq_right (show i ≠ g.rank from (lt_nextId hi).ne), stable.past i hi,
    (stable.restrict (g.closed i hi)).materialize]
  rfl

theorem rootAt_new (g : Group U P) (u : U) (msg : Message U P) :
    (g.publish u msg).rootAt g.rank = ⟨u, g.rank, g.tree u⟩ := by
  have past : (g.network u msg).dag.past g.rank = g.inbox u := parents_new _ _ _
  change Root.mk (if g.rank = g.rank then u else g.author g.rank) g.rank ((g.network u msg).materialize ((g.network u msg).dag.past g.rank)) = _
  rw [ite_eq_left rfl, past, ((g.unchanged u msg).restrict (g.sub u)).materialize]
  rfl

theorem Tracks.publish (h : g.Tracks roots) (u : U) (msg : Message U P)
    (ok : match msg with
          | .update .. => roots ⟨u, g.rank, g.tree u⟩
          | _ => True) : (g.publish u msg).Tracks roots := by
  intro i hi update
  change (g.network u msg).isUpdate i = true at update
  rcases Finset.mem_insert.mp hi with rfl | hi
  · have current : (g.network u msg).msg g.rank = msg := ite_eq_left rfl
    rw [Network.isUpdate, current] at update
    rw [g.rootAt_new]
    cases msg with
    | update => exact ok
    | _ => contradiction
  · rw [Network.isUpdate, (g.unchanged u msg).msg i hi] at update
    rw [rootAt_old u msg hi]
    exact h i hi update

theorem Tracks.deliver (h : g.Tracks roots) (u : U) (c : Nat) (x : U) :
    ∀ b, (g.deliver u c x).state = some b → b.Tracks roots := by
  unfold Group.deliver
  split
  · exact fun _ eq ↦ Option.some.inj eq ▸ h
  · split
    · split
      · rename_i i _ hi _
        have kept : (g.receive x i hi).Tracks roots := h
        exact fun _ eq ↦ Option.some.inj eq ▸ kept
      · exact fun _ eq ↦ Option.some.inj eq ▸ h
    · exact fun _ eq ↦ Option.some.inj eq ▸ h

theorem Tracks.read (h : g.Tracks roots) {u : U} {c : Nat} {v : Root U P}
    (hit : g.root u c = some v) : roots v := by
  unfold root at hit
  obtain ⟨i, _, valid⟩ := Option.bind_eq_some_iff.mp hit
  split at valid
  · rename_i ok
    obtain rfl := Option.some.inj valid
    simpa only [rootAt, ok.2.1] using h i ok.1 ok.2.2
  · contradiction

end Group

def Covered (s : Option (Group U P)) (roots : Root U P → Prop) : Prop :=
  ∀ g, s = some g → g.Tracks roots

theorem covered_none (roots : Root U P → Prop) : Covered none roots := fun _ h ↦ nomatch h

variable {roots : Root U P → Prop}

theorem Covered.of_some {g : Group U P} (h : g.Tracks roots) :
    Covered (some g) roots := fun _ eq ↦ Option.some.inj eq ▸ h

def Admits (roots : Root U P → Prop) : Option (Group U P) → Request U → Prop
  | _, .compromise _ => False
  | some g, .update x =>
    ((g.tree x).key x).isSome = true → roots ⟨x, g.rank, g.tree x⟩
  | _, _ => True

theorem Covered.read {s : State U P} {v : Root U P} (h : Covered s.1 roots)
    {u : U} {c : Nat} (got : Public.read s u c = some v) : roots v := by
  unfold Public.read at got
  split at got
  · contradiction
  obtain ⟨g, hg, valid⟩ := Option.bind_eq_some_iff.mp got
  exact (h _ hg).read valid

namespace Inputs

variable (I : Inputs U P) (k : Nat)

theorem process_covered {s : Option (Group U P)} {r : Request U}
    (h : Covered s roots) (ok : Admits roots s r) :
    Covered (I.process k s r).state roots := by
  cases r with
  | compromise => exact h
  | create u xs =>
    cases s with
    | some => cases xs <;> exact h
    | none =>
      cases xs with
      | cons => exact h
      | nil => exact Covered.of_some (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi))
  | add u x =>
    cases s with
    | none => exact h
    | some g =>
      rw [process]
      split
      · exact Covered.of_some ((h _ rfl).publish u (.add x (I.initial x)) trivial)
      · exact h
  | remove u x =>
    cases s with
    | none => exact h
    | some g =>
      rw [process]
      split
      · exact Covered.of_some ((h _ rfl).publish u (.remove x ((g.tree u).direct x)) trivial)
      · exact h
  | update u =>
    cases s with
    | none => exact h
    | some g =>
      rw [process]
      split
      · rename_i legal
        exact Covered.of_some ((h _ rfl).publish u
          (.update u (I.patch u g.rank (g.tree u)) ((g.tree u).direct u)) (ok legal))
      · exact h
  | deliver u c x =>
    cases s with
    | none => exact h
    | some g => exact (h _ rfl).deliver u c x
  | _ => cases s <;> exact h

theorem plain_covered {s : State U P} {r : Request U}
    (h : Covered s.1 roots) (ok : Admits roots s.1 r) :
    Covered (I.plain k s r).state.1 roots := by
  cases r with
  | challenge | reveal => exact h
  | _ => exact I.process_covered k h ok

theorem read_covered {s : State U P} {r : Request U} (h : Covered s.1 roots)
    {v : Root U P} (hit : (I.plain k s r).reply = .inr (some v)) : roots v := by
  cases r with
  | challenge u c | reveal u c => exact Covered.read h (u := u) (c := c) (Sum.inr.inj hit)
  | _ => contradiction

def FollowsRoots (pred : Root U P → Prop) (s : State U P) :
    Strategy U (Controller.Reply n (Reply U P)) → Prop
  | .stop _ => True
  | .ask r next => Admits pred s.1 r ∧
      ∀ y, FollowsRoots pred (I.plain k s r).state (next y)

def Multi (A : Game.Player U (Controller.Reply n (Reply U P))) (pred : Root U P → Prop) : Prop :=
  I.FollowsRoots k pred (none, ∅) (A (.inl (.ready I.initial)))

theorem script_roots {s : State U P} {a : Strategy U (Controller.Reply n (Reply U P))}
    (h : Covered s.1 roots) (many : I.FollowsRoots k roots s a)
    {T : Type} (j : Nat) (save : Transcript U → T) :
    (I.script k s j save a).All roots := by
  induction a generalizing s j save with
  | stop => trivial
  | ask r next ih =>
    rw [script]
    apply Program.reading_all _ _ _ _ (fun _ hit ↦ I.read_covered k h hit)
    exact fun y ↦ ih y (I.plain_covered k h many.1) (many.2 y) _ _

theorem tree_roots {A : Game.Player U (Controller.Reply n (Reply U P))}
    (many : I.Multi k A roots) : (I.tree A k).All roots :=
  I.script_roots k (s := (none, ∅)) (a := A (.inl (.ready I.initial)))
    (covered_none _) many 0 id

end Inputs
end Proofs.BeeKEM.Security.Live.Public

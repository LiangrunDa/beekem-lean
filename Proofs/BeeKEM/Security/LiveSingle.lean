module

public import Proofs.BeeKEM.Security.PublicMatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

variable {U : Type} [DecidableEq U] {P : Suite} {n : Nat}

namespace Group

def Only (g : Group U P) (p : Root U P) : Prop :=
  ∀ i ∈ g.seen, g.net.isUpdate i = true →
    Root.mk (g.author i) i (g.net.materialize (g.net.dag.past i)) = p

variable {g : Group U P} {p : Root U P}

theorem Only.publish (h : g.Only p) (u : U) (msg : Message U P)
    (ok : match msg with
          | .update .. => Root.mk u g.rank (g.tree u) = p
          | _ => True) : (g.publish u msg).Only p := by
  let N := g.network u msg
  have stable := g.unchanged u msg
  intro i hi isUpdate
  change N.isUpdate i = true at isUpdate
  change Root.mk (if i = g.rank then u else g.author i) i
    (N.materialize (N.dag.past i)) = _
  rcases Finset.mem_insert.mp hi with rfl | hi
  · have past : N.dag.past g.rank = g.inbox u := parents_new _ _ _
    have current : N.msg g.rank = msg := ite_eq_left rfl
    rw [Network.isUpdate, current] at isUpdate
    rw [ite_eq_left rfl, past, (stable.restrict (g.sub u)).materialize]
    cases msg with
    | update => exact ok
    | _ => contradiction
  · have prior := stable.restrict (g.closed i hi)
    rw [Network.isUpdate, stable.msg i hi] at isUpdate
    rw [ite_eq_right (show i ≠ g.rank from (lt_nextId hi).ne), stable.past i hi, prior.materialize]
    exact h i hi isUpdate

theorem Only.receive (h : g.Only p) (x : U) (i : Nat) (hi : i ∈ g.seen) :
    (g.receive x i hi).Only p := h

theorem Only.deliver (h : g.Only p) (u : U) (c : Nat) (x : U) :
    ∀ b, (g.deliver u c x).state = some b → b.Only p := by
  unfold Group.deliver
  split
  · exact fun _ eq ↦ Option.some.inj eq ▸ h
  · split
    · split
      · rename_i i _ hi _
        exact fun _ eq ↦ Option.some.inj eq ▸ h.receive x i hi
      · exact fun _ eq ↦ Option.some.inj eq ▸ h
    · exact fun _ eq ↦ Option.some.inj eq ▸ h

theorem Only.read (h : g.Only p) {u : U} {c : Nat} {v : Root U P}
    (hit : g.root u c = some v) : v = p := by
  unfold root at hit
  obtain ⟨i, _, valid⟩ := Option.bind_eq_some_iff.mp hit
  split at valid
  · rename_i ok
    obtain rfl := Option.some.inj valid
    simpa only [ok.2.1] using h i ok.1 ok.2.2
  · contradiction

end Group

def Scoped (s : Option (Group U P)) (p : Root U P) : Prop :=
  ∀ g, s = some g → g.Only p

theorem scoped_none (p : Root U P) : Scoped none p := fun _ h ↦ nomatch h

theorem Scoped.of_some {g : Group U P} {p : Root U P} (h : g.Only p) :
    Scoped (some g) p := fun _ eq ↦ Option.some.inj eq ▸ h

def Allowed (p : Root U P) : Option (Group U P) → Request U → Prop
  | _, .compromise _ => False
  | some g, .update x =>
    ((g.tree x).key x).isSome = true → Root.mk x g.rank (g.tree x) = p
  | _, _ => True

theorem Scoped.read {s : State U P} {p v : Root U P} (h : Scoped s.1 p)
    {u : U} {c : Nat} (got : Public.read s u c = some v) : v = p := by
  unfold Public.read at got
  split at got
  · contradiction
  obtain ⟨g, hg, valid⟩ := Option.bind_eq_some_iff.mp got
  exact (h _ hg).read valid

namespace Inputs

variable (I : Inputs U P) (k : Nat) {p : Root U P}

theorem process_scoped {s : Option (Group U P)} {r : Request U}
    (h : Scoped s p) (ok : Allowed p s r) :
    Scoped (I.process k s r).state p := by
  cases r with
  | compromise => exact h
  | create u xs =>
    cases s with
    | some => cases xs <;> exact h
    | none =>
      cases xs with
      | cons => exact h
      | nil => exact Scoped.of_some (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi))
  | add u x =>
    cases s with
    | none => exact h
    | some g =>
      rw [process]
      split
      · exact Scoped.of_some ((h _ rfl).publish u (.add x (I.initial x)) trivial)
      · exact h
  | remove u x =>
    cases s with
    | none => exact h
    | some g =>
      rw [process]
      split
      · exact Scoped.of_some ((h _ rfl).publish u (.remove x ((g.tree u).direct x)) trivial)
      · exact h
  | update u =>
    cases s with
    | none => exact h
    | some g =>
      rw [process]
      split
      · rename_i legal
        exact Scoped.of_some ((h _ rfl).publish u
          (.update u (I.patch u g.rank (g.tree u)) ((g.tree u).direct u)) (ok legal))
      · exact h
  | deliver u c x =>
    cases s with
    | none => exact h
    | some g => exact (h _ rfl).deliver u c x
  | _ => cases s <;> exact h

theorem plain_scoped {s : State U P} {r : Request U}
    (h : Scoped s.1 p) (ok : Allowed p s.1 r) :
    Scoped (I.plain k s r).state.1 p := by
  cases r with
  | challenge | reveal => exact h
  | _ => exact I.process_scoped k h ok

theorem plain_root {s : State U P} {r : Request U} (h : Scoped s.1 p)
    {v : Root U P} (hit : (I.plain k s r).reply = .inr (some v)) : v = p := by
  cases r with
  | challenge u c | reveal u c => exact Scoped.read h (u := u) (c := c) (Sum.inr.inj hit)
  | _ => contradiction

def Follows (root : Root U P) (s : State U P) :
    Strategy U (Controller.Reply n (Reply U P)) → Prop
  | .stop _ => True
  | .ask r next => Allowed root s.1 r ∧
      ∀ y, Follows root (I.plain k s r).state (next y)

def Single (A : Game.Player U (Controller.Reply n (Reply U P))) (u : U) (m : Nat)
    (tree : Tree U P) : Prop :=
  I.Follows k ⟨u, m, tree⟩ (none, ∅) (A (.inl (.ready I.initial)))

theorem script_only {s : State U P} {a : Strategy U (Controller.Reply n (Reply U P))}
    (h : Scoped s.1 p) (one : I.Follows k p s a)
    {T : Type} (j : Nat) (save : Transcript U → T) :
    (I.script k s j save a).All (· = p) := by
  induction a generalizing s j save with
  | stop => trivial
  | ask r next ih =>
    rw [script]
    apply Program.reading_all _ _ _ _ (fun _ hit ↦ I.plain_root k h hit)
    exact fun y ↦ ih y (I.plain_scoped k h one.1) (one.2 y) _ _

theorem tree_only {A : Game.Player U (Controller.Reply n (Reply U P))}
    {u : U} {m : Nat} {tree : Tree U P} (one : I.Single k A u m tree) :
    (I.tree A k).All (· = Root.mk u m tree) :=
  I.script_only k (s := (none, ∅)) (a := A (.inl (.ready I.initial)))
    (scoped_none _) one 0 id

end Inputs
end Proofs.BeeKEM.Security.Live.Public

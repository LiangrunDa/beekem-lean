module

public import Proofs.BeeKEM.Security.LiveSingle

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n q : Nat}
  {k m : Nat} {u : U} {tree : Tree U P}
  {A : Game.Player U (Controller.Reply n (Reply U P))}
  {pad key : Bits n} {D : Data U Ω P n} {x : Position.Input Ω (Bits n) q}

namespace Public.Inputs

variable {I J : Inputs U P}

theorem needs_of_allowed (initial : I.initial = J.initial)
    (patch : I.patch u m tree = J.patch u m tree)
    {s : Option (Group U P)} {r : Request U} (ok : Allowed ⟨u, m, tree⟩ s r) :
    I.Needs J k s r := by
  cases r with
  | compromise => contradiction
  | create x xs =>
    cases s with
    | some => cases xs <;> trivial
    | none =>
      cases xs with
      | nil => exact congrFun initial x
      | cons => trivial
  | add _ y =>
    cases s with
    | none => trivial
    | some => exact fun _ ↦ congrFun initial y
  | update v =>
    cases s with
    | none => trivial
    | some g =>
      intro legal
      obtain ⟨rfl, rfl, rfl⟩ := Root.mk.inj (ok legal)
      exact patch
  | _ => cases s <;> trivial

theorem along_of_follows {s : Public.State U P}
    {a : Strategy U (Controller.Reply n (Reply U P))}
    (history : Scoped s.1 ⟨u, m, tree⟩) (one : I.Follows k ⟨u, m, tree⟩ s a)
    (initial : I.initial = J.initial) (patch : I.patch u m tree = J.patch u m tree)
    {i : Nat} (target : i = m - 1) (t : Nat → Bits n) (dummy z : Bits n)
    (out other : Root U P → Bits n) (passed : Bool) :
    I.Along k i t dummy z out J other passed s a := by
  induction a generalizing passed s with
  | stop => trivial
  | ask r next ih =>
    refine ⟨needs_of_allowed initial patch one.1, ?_, ?_⟩
    · intro p got ne
      have eq := I.plain_root k history got
      exact False.elim (ne ((congrArg (fun q : Root U P ↦ q.op - 1) eq).trans target.symm))
    · intro b _
      exact ih b.2 (I.plain_scoped k history one.1) (one.2 b.2) _

theorem Single.along (one : I.Single k A u m tree)
    (initial : I.initial = J.initial) (patch : I.patch u m tree = J.patch u m tree)
    {i : Nat} (target : i = m - 1) (t : Nat → Bits n) (dummy z : Bits n)
    (out other : Root U P → Bits n) :
    I.Along k i t dummy z out J other false (none, ∅) (A (.inl (.ready I.initial))) :=
  along_of_follows (scoped_none _) one initial patch target t dummy z out other false

end Public.Inputs

namespace Data

variable {ω : Ω}

theorem single_hit (one : (D.publicInputs ω).Single k A u m tree)
    {i : Nat} {t : Nat → Bits n} {p : Public.Root U P}
    (hit : D.targetRoot ω k A i t = some p) :
    i = m - 1 ∧ p = ⟨u, m, tree⟩ := by
  obtain ⟨e, eq⟩ := Public.Program.locate_spec _ ((D.publicInputs ω).tree_only k one) hit
  exact ⟨e.symm.trans (congrArg (fun v : Public.Root U P ↦ v.op - 1) eq), eq⟩

theorem single_none (D : Data U Ω P n)
    (one : (D.publicInputs x.2.1).Single k A u m tree) (off : x.1 ≠ m - 1) :
    Position.select (D.controller.tree A k) Public.visible pad x = none := by
  rw [Position.select]
  split
  · cases eq : (D.controller.tree A k x.2.1).probe x.1 (Position.extend x.2.2 pad) with
    | none => rfl
    | some pair =>
      have value : (D.controller.tree A k x.2.1).value x.1 (Position.extend x.2.2 pad) =
          some pair.1 := by rw [ReadTree.value, eq, Option.map_some]
      obtain ⟨_, hit, _⟩ := D.value_hit _ _ _ _ _ value
      exact False.elim (off (single_hit one hit).1)
  · rfl

end Data

namespace Render

variable {s : Render U P n q}

theorem single_match (one : (D.publicInputs x.2.1).Single k A u m tree)
    (idx : s.index = x.1) (coins : s.coins = x.2.2) (target : x.1 = m - 1)
    (initial : (D.publicInputs x.2.1).initial = s.machine.initial)
    (patch : (D.publicInputs x.2.1).patch u m tree = s.machine.patch u m tree)
    (value : D.rootOutput x.2.1 ⟨u, m, tree⟩ = key) : s.Matches k A pad D x key where
  index_eq := idx
  coins_eq := coins
  start := congrArg (fun f ↦ A (.inl (.ready f))) initial
  steps z _ := one.along initial patch target _ _ z _ _
  value _ _ hit := by rw [(Data.single_hit one hit).2, value]

end Render
end Proofs.BeeKEM.Security.Live

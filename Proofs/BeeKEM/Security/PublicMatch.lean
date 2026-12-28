module

public import Proofs.BeeKEM.Security.LivePublicReplay
public import Proofs.BeeKEM.Security.LivePublicRoot
public import Proofs.BeeKEM.Security.PositionInput

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret

variable {U Ω : Type} {P : Suite} {n q : Nat}

structure Render (U : Type) (P : Suite) (n q : Nat) where
  index : Nat
  coins : Position.Prefix (Bits n) q
  machine : Public.Inputs U P
  other : ∀ p : Public.Root U P, p.op - 1 ≠ index → Bits n

namespace Render

variable (s : Render U P n q) [DecidableEq U] (k : Nat)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (pad : Bits n)

def output (p : Public.Root U P) : Bits n :=
  Public.offTarget s.index pad s.other p

def resume : Option (Bits n → Transcript U) :=
  if s.index < q then
    (((s.machine.tree A k).fill (Public.omitRoot s.index pad (s.output pad))).continuation
      s.index (Position.extend s.coins pad))
  else none

private theorem ext_next (pad : Bits n) {T : Type} {a b : Option (Bits n → T)}
    (eq : ∀ z, a.map (fun f ↦ f z) = b.map (fun f ↦ f z)) : a = b := by
  have test := eq pad
  cases a <;> cases b <;> simp_all only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq]
  exact funext eq

variable (D : Data U Ω P n) (x : Position.Input Ω (Bits n) q)

structure Matches (key : Bits n) : Prop where
  index_eq : s.index = x.1
  coins_eq : s.coins = x.2.2
  start : A (.inl (.ready (D.publicInputs x.2.1).initial)) =
    A (.inl (.ready s.machine.initial))
  steps : ∀ z, x.1 < q → (D.publicInputs x.2.1).Along k x.1 (Position.extend x.2.2 pad)
    pad z (D.rootOutput x.2.1) s.machine (s.output pad) false (none, ∅)
    (A (.inl (.ready (D.publicInputs x.2.1).initial)))
  value : ∀ p, x.1 < q → D.targetRoot x.2.1 k A x.1 (Position.extend x.2.2 pad) = some p →
    D.rootOutput x.2.1 p = key

variable {s k A pad D x} {key : Bits n}

theorem Matches.continuation (m : s.Matches k A pad D x key) (lt : x.1 < q) :
    ((D.controller.tree A k x.2.1).continuation x.1 (Position.extend x.2.2 pad)).map
      (fun next z ↦ Public.visible (next z)) = s.resume k A pad := by
  rw [resume, m.index_eq, m.coins_eq, ite_eq_left lt]
  apply ext_next pad
  intro z
  rw [Option.map_map, ← Public.Inputs.select_eq]
  exact (D.select_real x.2.1 k A x.1 (Position.extend x.2.2 pad) pad z).symm.trans
    ((D.publicInputs x.2.1).select_congr _ _ _ _ _ _ _ _ A m.start (m.steps z lt))

theorem Matches.select (m : s.Matches k A pad D x key) :
    Position.select (D.controller.tree A k) Public.visible pad x =
      (s.resume k A pad).map (fun next ↦ (key, next)) := by
  by_cases lt : x.1 < q
  · rw [Position.select, ite_eq_left lt, ← m.continuation lt, ReadTree.continuation]
    cases eq : (D.controller.tree A k x.2.1).probe x.1 (Position.extend x.2.2 pad) with
    | none => rfl
    | some pair =>
      have hit : (D.controller.tree A k x.2.1).value x.1 (Position.extend x.2.2 pad) =
          some pair.1 := by rw [ReadTree.value, eq, Option.map_some]
      obtain ⟨p, hp, _, _, he⟩ := D.value_hit x.2.1 k A x.1 (Position.extend x.2.2 pad) hit
      rw [← m.value p lt hp, he]
      rfl
  · simp only [Position.select, resume, m.index_eq, ite_eq_right lt, Option.map_none]

end Render
end Proofs.BeeKEM.Security.Live

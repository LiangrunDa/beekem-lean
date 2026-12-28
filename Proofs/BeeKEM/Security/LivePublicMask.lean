module

public import Proofs.BeeKEM.Security.LivePublicTree
public import Proofs.BeeKEM.Security.OperationOnce
public import Proofs.BeeKEM.Security.PositionProbe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret

variable {U Ω : Type} {P : Suite} {n : Nat} {T V K : Type}

namespace Public

def omitRoot (i : Nat) (dummy : Bits n) (out : Root U P → Bits n) (p : Root U P) : Bits n :=
  if p.op - 1 = i then dummy else out p

theorem Program.fill_mask (p : Program U P n T) (i : Nat) (dummy : Bits n)
    (out : Root U P → Bits n) :
    p.fill (omitRoot i dummy out) = (p.fill out).mask i dummy := by
  induction p with
  | stop => rfl
  | reveal _ _ ih | ask _ _ _ ih =>
    simp only [Program.fill, omitRoot, ReadTree.mask, ih]

theorem Program.fill_congr (p : Program U P n T) (i : Nat) (dummy : Bits n)
    {f g : Root U P → Bits n} (h : ∀ r, r.op - 1 ≠ i → f r = g r) :
    p.fill (omitRoot i dummy f) = p.fill (omitRoot i dummy g) := by
  apply congrArg (fun f ↦ p.fill f)
  funext r
  unfold omitRoot
  split
  · rfl
  · exact h _ ‹_›

variable (f : T → V) (D : ReadTree K T)

theorem mapResult_eval (p : ReadTree.Policy K) :
    (mapResult f D).eval p = f (D.eval p) := by
  induction D with
  | stop => rfl
  | reveal _ _ _ ih | ask _ _ _ _ ih => exact ih _

theorem mapResult_mask (i : Nat) (dummy : K) :
    (mapResult f D).mask i dummy = mapResult f (D.mask i dummy) := by
  induction D with
  | stop => rfl
  | reveal _ _ _ ih | ask _ _ _ _ ih => simp only [ReadTree.mask, mapResult, ih]

theorem mapResult_probe (i : Nat) (t : Nat → K) :
    (mapResult f D).probe i t =
      (D.probe i t).map fun p ↦ (p.1, fun z ↦ f (p.2 z)) := by
  induction D with
  | stop => rfl
  | reveal _ _ _ ih | ask _ _ _ _ ih =>
    simp only [ReadTree.probe, mapResult]
    split
    · simp [mapResult_eval]
    · exact ih _

theorem mapResult_continuation (i : Nat) (t : Nat → K) :
    (mapResult f D).continuation i t =
      (D.continuation i t).map fun next z ↦ f (next z) := by
  rw [ReadTree.continuation, ReadTree.continuation, mapResult_probe]
  simp only [Option.map_map, Function.comp_def]

theorem mapResult_value (i : Nat) (t : Nat → K) :
    (mapResult f D).value i t = D.value i t := by
  rw [ReadTree.value, ReadTree.value, mapResult_probe]
  simp only [Option.map_map, Function.comp_def]

def offTarget (i : Nat) (dummy : Bits n)
    (out : ∀ p : Root U P, p.op - 1 ≠ i → Bits n) (p : Root U P) : Bits n :=
  if h : p.op - 1 = i then dummy else out p h

theorem offTarget_eq (i : Nat) (dummy : Bits n) (out : Root U P → Bits n) :
    offTarget i dummy (fun p _ ↦ out p) = omitRoot i dummy out := by
  funext p
  unfold offTarget omitRoot
  split <;> rfl

def accept (k : Nat) (z : Bits n) (c : Option (Bits n → Transcript U)) : Prop :=
  ∃ next, c = some next ∧ Game.Accept k true (next z)

theorem accept_visible (k : Nat) (z : Bits n) (c : Option (Bits n → Transcript U)) :
    accept k z (c.map fun next y ↦ visible (next y)) ↔ accept k z c := by
  cases c <;> simp [accept, Game.Accept, visible]

end Public

namespace Data

variable [DecidableEq U] (D : Data U Ω P n) (ω : Ω) (k : Nat)
  (A : Game.Player U (Controller.Reply n (Reply U P)))
  (i : Nat) (dummy : Bits n) (t : Nat → Bits n)

theorem public_continuation :
    (((D.publicInputs ω).tree A k).fill
      (Public.omitRoot i dummy (D.rootOutput ω))).continuation i t =
    ((D.controller.tree A k ω).continuation i t).map (fun next z ↦ Public.visible (next z)) := by
  rw [Public.Program.fill_mask, D.tree_project, Public.mapResult_mask,
    Public.mapResult_continuation, (D.numbered.tree_once A k ω).mask_continuation]

theorem public_continuation_accept (z : Bits n) :
    Public.accept k z ((((D.publicInputs ω).tree A k).fill
      (Public.omitRoot i dummy (D.rootOutput ω))).continuation i t) ↔
    Public.accept k z ((D.controller.tree A k ω).continuation i t) := by
  rw [D.public_continuation, Public.accept_visible]

theorem public_value :
    (((D.publicInputs ω).tree A k).fill (D.rootOutput ω)).value i t =
      (D.controller.tree A k ω).value i t := by
  rw [D.tree_project, Public.mapResult_value]

theorem public_accept (p : ReadTree.Policy (Bits n)) :
    Game.Accept k true ((((D.publicInputs ω).tree A k).fill (D.rootOutput ω)).eval p) ↔
      Game.Accept k true ((D.controller.tree A k ω).eval p) := by
  rw [D.tree_project, Public.mapResult_eval]
  exact (Public.visible_agree _).accept k true

end Data
end Proofs.BeeKEM.Security.Live

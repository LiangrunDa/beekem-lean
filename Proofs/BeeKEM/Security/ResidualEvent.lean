module

public import Proofs.BeeKEM.Security.SelectOracle
public import Proofs.BeeKEM.Security.GeneralSelectAuto

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Residual

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

abbrev Rule (m : Nat) := Transcript (User m) → Bool

variable (F : Plan m q L) (ok : Rule m)

def splitPlan : Plan m q (L+1) where
  part i t := if ok t then (F.part i t).succ else 0
  mask i := Fin.cases ⟨fun _ ↦ true,fun _ ↦ true⟩ (F.mask i)
  active i r := by
    cases r using Fin.cases with
    | zero => rfl
    | succ s => exact F.active i s

@[simp] theorem mask (i : Slot q) (r : Fin L) :
    (splitPlan F ok).mask i r.succ = F.mask i r := rfl

def outside (k : Nat) (t : Transcript (User m)) : Prop :=
  Game.Accept k true t ∧ ok t = false

theorem zero (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    accept (splitPlan F ok).part k i 0 t ↔ Screen.Accept k i.val t ∧ ok t = false := by
  cases hit : ok t <;> simp [accept, splitPlan, hit]

theorem succ (k : Nat) (i : Slot q) (r : Fin L) (t : Transcript (User m)) :
    accept (splitPlan F ok).part k i r.succ t ↔ accept F.part k i r t ∧ ok t = true := by
  cases hit : ok t <;> simp [accept, splitPlan, hit, (Fin.succ_ne_zero r).symm]

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (k : Nat)

def event (b : Bool) : Set (Coins Ω (Bits n)) :=
  {ω | outside ok k (Public.visible ((D.derived f).game.run (B ω.1) k (fun _ ↦ b) ω))}

theorem first : event ok D f B k true =
    Position.stage (D.derivedView f B k) (outside ok k) 0 := by
  ext ω
  rw [event, Position.stage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, D.derived_tree]
  rw [show Controller.schedule (fun _ ↦ true) ω.2 = ReadTree.cut 0 ω.2 by
    funext e j z
    simp [Controller.schedule, ReadTree.cut]]
  rfl

theorem ideal (x : Ω) :
    FreshTape.series (uniform n) (Prod.mk x ⁻¹' event ok D f B k false) =
    FreshTape.series (uniform n) {t | outside ok k ((D.derivedView f B k x).eval
      (ReadTree.indexed (fun e _ ↦ e) t))} := by
  let out := fun p ↦ f x p.op (D.rootOutput x p)
  let I := D.publicInputs x
  have eq := ReadTree.change_index (uniform n) (outside ok k) (I.tree_fresh out k (B x))
    (I.tree_once (B x) k out).by_position
  refine Eq.trans (congrArg _ ?_) eq
  ext t
  simp only [event, Set.mem_preimage, Set.mem_ofPred_eq, D.derived_tree]
  rfl

theorem mark (i : Slot q) (b : Bool) :
    Position.event (D.derivedView f B k) (outside ok k) i.val b =
    Position.event (D.derivedView f B k) (accept (splitPlan F ok).part k i 0) i.val b := by
  ext ω
  simp only [Position.event, Set.mem_ofPred_eq]
  cases hit : (D.derivedView f B k ω.1).probe i.val ω.2 with
  | none => rfl
  | some a =>
    obtain ⟨v, go⟩ := a
    obtain ⟨u,c,actual⟩ := D.derived_probe f k (B ω.1) ω.1 i.val ω.2 hit
    rw [Position.observe, Position.observe, zero]
    exact ⟨fun h ↦ ⟨⟨h.1, ⟨u,c,(actual _).1⟩, u,(actual _).2⟩,h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Residual

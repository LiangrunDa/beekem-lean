module

public import Proofs.BeeKEM.PPT.Frontier.IntakePriceKey
public import Proofs.BeeKEM.PPT.Frontier.IntakePriceEnc

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Intake

open Phase.Private.Window
open Moving (size)

open Levels.Family (cut add_small)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Residual (Amount magnitude)
open scoped ENNReal

variable {J : Type} [Fintype J] {q p : Nat → Nat}

theorem sum_small {v : J → Amount} (small : ∀ j, PPT.WindowSmall q (v j)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal (∑ j, 2 * cut q (v j) z k)) := by
  classical
  suffices all : ∀ s : Finset J,
      UniformSmall (fun z k ↦ ENNReal.ofReal (∑ j ∈ s, 2 * cut q (v j) z k)) from all Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ENNReal.ofReal_zero]
    exact ⟨_,Negligible.zero,fun _ _ _ ↦ le_rfl⟩
  | @insert j s out ih =>
    have unit := Layers.doubled (v := fun z k ↦ 2 * v j z k) (small j) (fun _ _ ↦ le_rfl)
    refine (unit.add ih).mono fun z k _ ↦ ?_
    rw [Finset.sum_insert out]
    exact ENNReal.ofReal_add_le

theorem group_small {v : J → Amount} {a : Amount} (small : ∀ j, PPT.WindowSmall q (v j))
    (pp : PolyBound p)
    (cap : ∀ z k, 1 ≤ k → k ≤ q z+2 → |a z k| ≤ (p z : ℝ) * ∑ j, 2 * v j z k) :
    UniformSmall (magnitude (cut q a)) := by
  refine ((sum_small small).mul_poly pp).mono fun z k hp ↦ ?_
  refine (ENNReal.ofReal_le_ofReal (cap z (clipped q z k) (clipped_pos q z hp)
    (clipped_le q z k))).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact le_rfl

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

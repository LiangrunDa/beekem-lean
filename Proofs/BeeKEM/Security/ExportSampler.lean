module

public import Proofs.BeeKEM.Security.ExportBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Export

open MeasureTheory Batch.Path IdealSecret Averaging Finset
open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W : Type} {n h N Q : Nat}
    (F : Linear.Roots P W n h N Q) (enc : P.DK → Bits n)

def observer : Sampler (HKR P (Pool.Sim P W h N)) where
  challenges := Q
  layers := 1
  active _ := 1
  table j := if lt : j < Q then
    let call := Slot.run (test (F ⟨j, lt⟩) enc) false
    ⟨fun _ ↦ call, fun _ ↦ call⟩
  else Batch.idle

theorem allows : (observer F enc).Allows (fun B ↦ B.count ≤ 1) := by
  intro j lt l _
  change j < Q at lt
  simp only [observer, dite_eq_left lt]
  apply Row.allows
  · exact fun _ _ ↦ le_rfl
  · exact fun _ _ ↦ le_rfl

theorem observer_average (H : HKR P (Pool.Sim P W h N) → Bool → ℝ) (b : Bool) :
    (observer F enc).prob H b = Wave.average (fun i ↦ H (test (F i) enc)) b := by
  unfold Sampler.prob Averaging.uniform
  change (∑ j ∈ range Q, ∑ l ∈ range (2*1), prob H (((observer F enc).table j).slot 1 1 l) b) /
    (2 * (Q : ℝ) * ((1 : Nat) : ℝ)) = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp [observer, Row.slot, sum_range_succ, prob, Hybrid.output, Wave.average,
    sum_add_distrib, div_eq_mul_inv]
  ring

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

theorem observer_prob (b : Bool) :
    (observer F enc).prob (hkr (tapes S h N)) b = testOut F S enc b :=
  observer_average F enc _ b

end Proofs.BeeKEM.Security.Export

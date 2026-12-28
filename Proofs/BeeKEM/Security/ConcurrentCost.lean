module

public import Proofs.BeeKEM.Security.ConcurrentPath

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n q h : Nat}
  [MeasurableSpace Ω] {μ : Measure Ω}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

structure Reduction (U : Type) (P : Suite) {Ω : Type} [MeasurableSpace Ω]
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (μ : Measure Ω) (n q h : Nat) where
  W : Type
  [space : MeasurableSpace W]
  [count : Countable W]
  [single : MeasurableSingletonClass W]
  width : Fin h → Nat
  source : Sources P W
  fill : P.SK
  simulator : Simulator U P W n q h
  coupling : Coupling μ source n q width

attribute [instance] Reduction.space Reduction.count Reduction.single

namespace Reduction

variable (L : Reduction U P μ n q h) (D : Data U Ω P n)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (k : Nat)

def delivery := (D.replay A k L.fill L.simulator).delivery

noncomputable def hk : ℝ≥0∞ :=
  ENNReal.ofReal |diff ((L.delivery D A k).testH L.width L.source)|

noncomputable def se : ℝ≥0∞ :=
  ENNReal.ofReal |diff ((L.delivery D A k).testE L.width L.source)|

noncomputable def output : ℝ≥0∞ :=
  ENNReal.ofReal ((L.delivery D A k).outputGap L.width L.source)

noncomputable def error : ℝ≥0∞ :=
  ENNReal.ofReal (D.mismatch A k L.fill L.simulator L.coupling)

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ]

theorem bound :
    ENNReal.ofReal |diff (Position.prob μ (uniform n) (D.controller.tree A k)
      (Game.Accept k true) q)| ≤
        ((2*h : Nat) : ℝ≥0∞) * (L.hk D A k + L.se D A k) + L.output D A k +
          (2 : ℝ≥0∞) * L.error D A k := by
  refine (ENNReal.ofReal_le_ofReal
    (D.position_bound A k L.fill L.simulator L.coupling)).trans ?_
  apply ENNReal.ofReal_add_le.trans
  apply add_le_add
  · unfold Delivery.expense
    apply ENNReal.ofReal_add_le.trans
    apply add_le_add _ le_rfl
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (h : ℝ)),
      ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ENNReal.ofReal_natCast]
    exact mul_le_mul_right ENNReal.ofReal_add_le _
  · rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [ENNReal.ofReal_ofNat]
    exact le_rfl

end Reduction
end Proofs.BeeKEM.Security.Live

module

public import Proofs.BeeKEM.Security.PathBound
public import Proofs.BeeKEM.Security.Family

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path.Delivery

open MeasureTheory IdealSecret
open scoped ENNReal

variable {P : Suite} {W : Type} {h n : Nat}

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (D : Delivery P W n h) (width : Fin h → Nat) (S : Sources P W)

noncomputable def hk : ℝ≥0∞ := ENNReal.ofReal |diff (D.testH width S)|

noncomputable def se : ℝ≥0∞ := ENNReal.ofReal |diff (D.testE width S)|

noncomputable def outGap : ℝ≥0∞ := ENNReal.ofReal (D.outputGap width S)

theorem expense_le : ENNReal.ofReal (D.expense width S) ≤
    ((2*h : Nat) : ℝ≥0∞) * (D.hk width S + D.se width S) + D.outGap width S := by
  unfold expense
  apply ENNReal.ofReal_add_le.trans
  apply add_le_add _ le_rfl
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (h : ℝ)),
    ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ENNReal.ofReal_natCast]
  exact mul_le_mul_right ENNReal.ofReal_add_le _

end Proofs.BeeKEM.Security.Batch.Path.Delivery

namespace Proofs.BeeKEM.Security.Batch.Path

open scoped ENNReal

variable {P : Nat → Suite} {W : Nat → Type} {bits h : Nat → Nat}
    [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).PK]
    [∀ z, MeasurableSpace (P z).SK] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins]

theorem small_expense (D : ∀ z, Nat → Delivery (P z) (W z) (bits z) (h z))
    (width : ∀ z, Fin (h z) → Nat) (S : ∀ z, Sources (P z) (W z)) (poly : PolyBound h)
    (nike : UniformSmall (fun z k ↦ (D z k).hk (width z) (S z)))
    (enc : UniformSmall (fun z k ↦ (D z k).se (width z) (S z)))
    (out : UniformSmall (fun z k ↦ (D z k).outGap (width z) (S z))) :
    UniformSmall (fun z k ↦ ENNReal.ofReal ((D z k).expense (width z) (S z))) :=
  (((nike.add enc).mul_poly ((PolyBound.const 2).mul poly)).add out).mono
    fun _ _ _ ↦ Delivery.expense_le _ _ _

end Proofs.BeeKEM.Security.Batch.Path

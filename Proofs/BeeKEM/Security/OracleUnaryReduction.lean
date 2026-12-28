module

public import Proofs.BeeKEM.Security.OracleUnaryLaw
public import Proofs.BeeKEM.Security.OracleUnaryProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

namespace Unary

theorem unsquare {a : Nat → ℝ≥0∞} (h : Negligible (fun z ↦ (a z)^2)) : Negligible a := by
  intro d
  obtain ⟨i,hi⟩ := h (d*2)
  refine ⟨i,fun z hz ↦ ?_⟩
  have h1 := hi z hz
  rw [pow_mul,← mul_pow,pow_two] at h1
  by_contra! gt
  exact h1.not_gt (gt.trans_le (le_mul_of_one_le_right zero_le gt.le))

variable {A X : Nat → Type} {n : Nat → Nat}
    {M : ∀ z, Machine (A z) (X z)} {G : ∀ z, Generator (X z)}
    {v : Programs A} {H : Programs A → Prop}

def Stabilizes (rate : ∀ z, Program (A z) → ℝ) (n : Nat → Nat) (H : Programs A → Prop) : Prop :=
  ∀ v, H v → ∀ z k, 1 ≤ k → ∃ t, 1 ≤ t ∧ t ≤ n z ∧ rate z (v z k) = rate z (v z t)

variable [∀ z, MeasurableSpace (X z)]
    (μ : ∀ z, Measure (X z)) [∀ z, IsProbabilityMeasure (μ z)]
    [∀ z, Countable (X z)] [∀ z, MeasurableSingletonClass (X z)]

noncomputable def rate (M : ∀ z, Machine (A z) (X z)) (z : Nat) (p : Program (A z)) : ℝ :=
  p.gap (μ z) (M z).bit

theorem bound (pos : ∀ z, 0 < n z) (law : ∀ z, (G z).Law (μ z))
    (cap : Stabilizes (rate μ M) n H) (allowed : H v) (z k : Nat) (hk : 1 ≤ k) :
    ENNReal.ofReal (rate μ M z (v z k)) ^ 2 ≤
      (n z : ℝ≥0∞) * (2 * ENNReal.ofReal (rate μ M z (translate M G pos v z))) := by
  obtain ⟨t,pt,lt,same⟩ := cap v allowed z k hk
  let i : Fin (n z) := ⟨t-1,by omega⟩
  have eq : slice v n z i = v z t := by
    change v z (t-1+1) = _
    rw [Nat.sub_add_cancel pt]
  have le := (M z).gap_bound (μ z) (slice v n z) (pos z) (law z) i
  rw [eq] at le
  have nn : 0 ≤ rate μ M z (v z t) := abs_nonneg _
  rw [same,← ENNReal.ofReal_pow nn]
  apply (ENNReal.ofReal_le_ofReal le).trans
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num only [ENNReal.ofReal_ofNat]
  exact le_rfl

theorem recover (pos : ∀ z, 0 < n z) (pn : PolyBound n)
    (law : ∀ z, (G z).Law (μ z)) (gen : Generator.Fast G)
    (pm : PolyBound fun z ↦ (M z).fee)
    (cap : Stabilizes (rate μ M) n H)
    (secure : Secure (rate μ M) (fun z ↦ (M z).price) (image M G pos H)) :
    RandomBits.Secure (rate μ M) (fun z ↦ (M z).price) H := by
  intro t allowed fast
  have sm := secure (translate M G pos t) ⟨t,allowed,fast,rfl⟩ (efficient gen pos pn pm fast)
  apply UniformSmall.iff_schedules.mpr
  intro k pk
  apply unsquare
  refine ((sm.mul_poly (PolyBound.const 2)).mul_poly pn).mono fun z ↦ ?_
  simpa only [Nat.cast_ofNat] using bound μ pos law cap allowed z (k z) (pk z)

end Unary

end Proofs.BeeKEM.Security.Oracle.RandomBits

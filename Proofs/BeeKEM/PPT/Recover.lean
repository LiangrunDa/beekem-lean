module

public import Proofs.BeeKEM.PPT.Tests

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Phase.Learning.Meter (Generator)
open Oracle Oracle.RandomBits

variable {q : Nat → Nat}

private theorem recover {A X : Nat → Type} {v : Programs A}
    (M : ∀ z, Unary.Machine (A z) (X z)) (G : ∀ z, Generator (X z))
    [∀ z, MeasurableSpace (X z)] (μ : ∀ z, Measure (X z))
    [∀ z, IsProbabilityMeasure (μ z)] [∀ z, Countable (X z)]
    [∀ z, MeasurableSingletonClass (X z)]
    (law : ∀ z, (G z).Law (μ z)) (pq : PolyBound q)
    (same : ∀ z k, 1 ≤ k →
      Unary.rate μ M z (v z k) = Unary.rate μ M z (v z (clipped q z k)))
    (small : Negligible (fun z ↦ ENNReal.ofReal
      (Unary.rate μ M z (Unary.translate M G (Unary.rangePos q) v z))))
    {p : Nat → Nat → ℝ} (le : ∀ z k, 1 ≤ k → p z k ≤ 2 * Unary.rate μ M z (v z k)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal (p z k)) := by
  have cap : Unary.Stabilizes (Unary.rate μ M) (fun z ↦ q z + 2) (· = v) := by
    rintro _ rfl z k hk
    exact ⟨clipped q z k, clipped_pos q z hk, clipped_le q z k, same z k hk⟩
  have uniform : UniformSmall (fun z k ↦ ENNReal.ofReal (Unary.rate μ M z (v z k))) := by
    apply UniformSmall.iff_schedules.mpr
    intro k pk
    apply Unary.unsquare
    refine ((small.mul_poly (PolyBound.const 2)).mul_poly
      (pq.add (PolyBound.const 2))).mono fun z ↦ ?_
    simpa only [Nat.cast_ofNat] using
      Unary.bound μ (Unary.rangePos q) law cap rfl z (k z) (pk z)
  refine (uniform.mul_poly (PolyBound.const 2)).mono fun z k hk ↦ ?_
  apply (ENNReal.ofReal_le_ofReal (le z k hk)).trans
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

variable {P : Nat → Suite} {bits : Nat → Nat} {S : Setup P bits}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem recover_key {v : Programs (fun z ↦ Atomic.Key (P z))} (pq : PolyBound q)
    (same : ∀ z k, 1 ≤ k → keyGap (S.S z).pairs (S.S z).keys (v z k) =
      keyGap (S.S z).pairs (S.S z).keys (v z (clipped q z k)))
    (small : KeySmall S (Unary.translate (fun z ↦ Unary.key (P z))
      (Unary.keyGen S.T) (Unary.rangePos q) v))
    {p : Nat → Nat → ℝ} (le : ∀ z k, 1 ≤ k →
      p z k ≤ 2 * keyGap (S.S z).pairs (S.S z).keys (v z k)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal (p z k)) :=
  recover (v := v) (fun z ↦ Unary.key (P z)) (Unary.keyGen S.T)
    (fun z ↦ ((S.S z).pairs.prod (S.S z).pairs).prod (S.S z).keys)
    (fun z ↦ Generator.law_both _ _
      (Generator.law_both _ _ (S.law.pairs z) (S.law.pairs z)) (S.law.keys z))
    pq same small le

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK] in
theorem recover_cipher {v : Programs (fun z ↦ Atomic.Cipher (P z))} (pq : PolyBound q)
    (same : ∀ z k, 1 ≤ k → cipherGap (S.S z).keys (S.S z).coins (v z k) =
      cipherGap (S.S z).keys (S.S z).coins (v z (clipped q z k)))
    (small : CipherSmall S (Unary.translate (fun z ↦ Unary.cipher (Atomic.length P bits z))
      (Unary.cipherGen S.T) (Unary.rangePos q) v))
    {p : Nat → Nat → ℝ} (le : ∀ z k, 1 ≤ k →
      p z k ≤ 2 * cipherGap (S.S z).keys (S.S z).coins (v z k)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal (p z k)) :=
  recover (v := v) (fun z ↦ Unary.cipher (Atomic.length P bits z)) (Unary.cipherGen S.T)
    (fun z ↦ (S.S z).keys.prod (S.S z).coins)
    (fun z ↦ Generator.law_both _ _ (S.law.keys z) (S.law.coins z))
    pq same small le

omit [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem recover_root {v : Programs (fun z ↦ Atomic.Output (P z) (bits z))} (pq : PolyBound q)
    (same : ∀ z k, 1 ≤ k → outputGap (S.S z).pairs (S.e z) (v z k) =
      outputGap (S.S z).pairs (S.e z) (v z (clipped q z k)))
    (small : RootSmall S (Unary.translate (fun z ↦ Unary.output (S.e z))
      (Unary.outputGen S.T bits) (Unary.rangePos q) v))
    {p : Nat → Nat → ℝ} (le : ∀ z k, 1 ≤ k →
      p z k ≤ 2 * outputGap (S.S z).pairs (S.e z) (v z k)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal (p z k)) :=
  recover (v := v) (fun z ↦ Unary.output (S.e z)) (Unary.outputGen S.T bits)
    (fun z ↦ (S.S z).pairs.prod (uniform (bits z)))
    (fun z ↦ Generator.law_both _ _ (S.law.pairs z) (bits_law _))
    pq same small le

end Proofs.BeeKEM.Security.PPT

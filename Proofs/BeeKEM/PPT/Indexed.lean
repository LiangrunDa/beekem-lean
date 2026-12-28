module

public import Proofs.BeeKEM.PPT.Tests

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Phase.Learning.Meter (Generator)
open Live.Wide.Select
open Lottery.Retry (mean mean_const)
open Oracle Oracle.RandomBits
open scoped ENNReal

def WindowSmall (q : Nat → Nat) (rate : Nat → Nat → ℝ) : Prop :=
  ∃ ε : Nat → ℝ, Negligible (fun z ↦ ENNReal.ofReal (ε z)) ∧
    ∀ z k, 1 ≤ k → k ≤ q z + 2 → rate z k ≤ ε z

private theorem square_small {p : Nat → ℝ≥0∞} (h : Negligible p) :
    Negligible (fun z ↦ (p z) ^ 2) := by
  intro d
  obtain ⟨i, hi⟩ := h d
  obtain ⟨j, hj⟩ := h 0
  refine ⟨max i j, fun z hz ↦ ?_⟩
  obtain ⟨zi, zj⟩ := max_le_iff.mp hz
  have le : p z ≤ 1 := by simpa using hj z zj
  simp only [pow_two, ← mul_assoc]
  exact (mul_le_of_le_one_right zero_le le).trans (hi z zi)

private theorem single_le {A X : Type} (M : Unary.Machine A X)
    [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] {G : Generator X} (law : G.Law μ)
    {n : Nat} (v : Fin n → Program A) (pos : 0 < n) {ε : ℝ}
    (limit : ∀ i, (v i).gap μ M.bit ≤ ε) :
    (M.single v pos G).gap μ M.bit ≤ ε ^ 2 := by
  rw [M.gap_formula μ v pos law]
  refine (mul_le_of_le_one_left (abs_nonneg _) (weight_le_one _)).trans ?_
  have nn : 0 ≤ mean (fun i ↦ ((v i).gap μ M.bit) ^ 2) := by
    unfold mean
    positivity
  rw [abs_of_nonneg nn]
  exact (Common.Sample.mean_le (fun i ↦ pow_le_pow_left₀ (abs_nonneg _) (limit i) 2)).trans_eq
    (mean_const pos _)

variable {q : Nat → Nat}

private theorem indexed {A X : Nat → Type} {v : Programs A}
    (M : ∀ z, Unary.Machine (A z) (X z)) (G : ∀ z, Generator (X z))
    [∀ z, MeasurableSpace (X z)] (μ : ∀ z, Measure (X z))
    [∀ z, IsProbabilityMeasure (μ z)] [∀ z, Countable (X z)]
    [∀ z, MeasurableSingletonClass (X z)]
    (law : ∀ z, (G z).Law (μ z))
    (h : WindowSmall q (fun z k ↦ Unary.rate μ M z (v z k))) :
    Negligible (fun z ↦ ENNReal.ofReal
      (Unary.rate μ M z (Unary.translate M G (Unary.rangePos q) v z))) := by
  obtain ⟨ε, small, limit⟩ := h
  refine (square_small small).mono fun z ↦ ?_
  have nn : 0 ≤ ε z := (abs_nonneg _).trans (limit z 1 le_rfl (Unary.rangePos q z))
  rw [← ENNReal.ofReal_pow nn]
  apply ENNReal.ofReal_le_ofReal
  exact single_le (M z) (μ z) (law z) (Unary.slice v (fun z ↦ q z + 2) z)
    (Unary.rangePos q z) (fun i ↦ limit z (i.val + 1) (Nat.succ_pos _) i.isLt)

variable {P : Nat → Suite} {bits : Nat → Nat} {S : Setup P bits}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem indexed_key {v : Programs (fun z ↦ Atomic.Key (P z))}
    (h : WindowSmall q (fun z k ↦ keyGap (S.S z).pairs (S.S z).keys (v z k))) :
    KeySmall S (Unary.translate (fun z ↦ Unary.key (P z)) (Unary.keyGen S.T)
      (Unary.rangePos q) v) :=
  indexed (v := v) (fun z ↦ Unary.key (P z)) (Unary.keyGen S.T)
    (fun z ↦ ((S.S z).pairs.prod (S.S z).pairs).prod (S.S z).keys)
    (fun z ↦ Generator.law_both _ _
      (Generator.law_both _ _ (S.law.pairs z) (S.law.pairs z)) (S.law.keys z)) h

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK] in
theorem indexed_cipher {v : Programs (fun z ↦ Atomic.Cipher (P z))}
    (h : WindowSmall q (fun z k ↦ cipherGap (S.S z).keys (S.S z).coins (v z k))) :
    CipherSmall S (Unary.translate (fun z ↦ Unary.cipher (Atomic.length P bits z))
      (Unary.cipherGen S.T) (Unary.rangePos q) v) :=
  indexed (v := v) (fun z ↦ Unary.cipher (Atomic.length P bits z)) (Unary.cipherGen S.T)
    (fun z ↦ (S.S z).keys.prod (S.S z).coins)
    (fun z ↦ Generator.law_both _ _ (S.law.keys z) (S.law.coins z)) h

omit [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem indexed_root {v : Programs (fun z ↦ Atomic.Output (P z) (bits z))}
    (h : WindowSmall q (fun z k ↦ outputGap (S.S z).pairs (S.e z) (v z k))) :
    RootSmall S (Unary.translate (fun z ↦ Unary.output (S.e z)) (Unary.outputGen S.T bits)
      (Unary.rangePos q) v) :=
  indexed (v := v) (fun z ↦ Unary.output (S.e z)) (Unary.outputGen S.T bits)
    (fun z ↦ (S.S z).pairs.prod (uniform (bits z)))
    (fun z ↦ Generator.law_both _ _ (S.law.pairs z) (bits_law _)) h

end Proofs.BeeKEM.Security.PPT

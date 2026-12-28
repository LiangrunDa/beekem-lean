import Scratch.BeeKEMPPT.PadEnergy
import Scratch.BeeKEMPPT.PadCriterion

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

variable {P : ℕ → Suite} {bits m q r u : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) (T : Test → Bool)

open Finset

def bulk (S : Setup P bits) (W : Wire P) (T : Test → Bool) (u : ℕ → ℕ) (z : ℕ) :=
  𝔼 k, 𝔼 j, energy S W T u z k j

def diagonal (S : Setup P bits) (W : Wire P) (T : Test → Bool) (u : ℕ → ℕ) (z : ℕ) :=
  𝔼 k, energy S W T u z k k

theorem positive (u : ℕ → ℕ) (z : ℕ) (k j : Bits (bits z)) : 0 ≤ energy S W T u z k j :=
  expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _

theorem bulk_eq (u : ℕ → ℕ) (z : ℕ) :
    apart S W (squared p T u) (extra S u) z = bulk S W T u z := by
  rw [apart_eq]
  simp_rw [energy_eq,bulk]

theorem diagonal_eq (u : ℕ → ℕ) (z : ℕ) :
    together S W (squared p T u) (extra S u) z = diagonal S W T u z := by
  rw [together_eq]
  simp_rw [energy_eq,diagonal]

theorem second {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, f i ^ 2 := by
  simpa only [one_mul, one_pow, Fintype.expect_one] using
    expect_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1 : ℝ)) f

theorem table_le (u : ℕ → ℕ) (z : ℕ) (k j : Bits (bits z)) :
    (table S W T u z k j)^2 ≤ energy S W T u z k j := by
  rw [table_eq,energy]
  exact (second _).trans (expect_le_expect fun _ _ ↦
    (second _).trans (expect_le_expect fun _ _ ↦ second _))

theorem diagonal_le (u : ℕ → ℕ) (z : ℕ) :
    (together S W T u z)^2 ≤ diagonal S W T u z := by
  rw [together_eq]
  exact (second _).trans (expect_le_expect fun _ _ ↦ table_le T _ _ _ _)

theorem sqrt_bound {f g : ℕ → ℝ} (hg : Crypto.Negligible (fun z ↦ ‖g z‖₊))
    (le : ∀ z, f z ^ 2 ≤ g z) : Crypto.Negligible (fun z ↦ ‖f z‖₊) := by
  refine Crypto.negligible_of_le hg.sqrt fun z ↦ NNReal.le_sqrt_iff_sq_le.mpr ?_
  suffices ‖f z‖₊ ^ 2 ≤ ‖g z‖₊ from this
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_pow,coe_nnNorm,Real.norm_eq_abs,sq_abs]
  exact (le z).trans (le_abs_self _)

variable
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include p

theorem bulk_negligible (hk : HKR S W) (se : SingleCPA S W)
    (ht : Time T) (hu : ComputableInPolyTime u encUnary encUnary) :
    Crypto.Negligible (fun z ↦ ‖bulk S W T u z‖₊) := by
  have h := apart_negligible p (squared p T u) (extra S u) hk se
    (squared_time p T ht hu) (extra_time hu p)
  simp_rw [bulk_eq] at h
  exact h

theorem unsigned_iff (hk : HKR S W) (se : SingleCPA S W) :
    (∀ (Z : Test → Bool) (l : ℕ → ℕ), Time Z → ComputableInPolyTime l encUnary encUnary →
      Crypto.Negligible (fun z ↦ ‖together S W Z l z - apart S W Z l z‖₊)) ↔
    (∀ (Z : Test → Bool) (l : ℕ → ℕ), Time Z → ComputableInPolyTime l encUnary encUnary →
      Crypto.Negligible (fun z ↦ ‖diagonal S W Z l z‖₊)) := by
  constructor
  · intro h Z l ht hu
    have ha := apart_negligible p (squared p Z l) (extra S l) hk se
      (squared_time p Z ht hu) (extra_time hu p)
    have h' := (minus_iff ha).mp (h _ _ (squared_time p Z ht hu) (extra_time hu p))
    simp_rw [diagonal_eq] at h'
    exact h'
  intro h Z l ht hu
  exact (minus_iff (apart_negligible p Z l hk se ht hu)).mpr
    (sqrt_bound (h Z l ht hu) (diagonal_le Z l))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end

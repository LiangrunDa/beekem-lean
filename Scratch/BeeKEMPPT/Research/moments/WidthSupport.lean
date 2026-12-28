import Scratch.BeeKEMPPT.ConditionalHKR

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.WidthSupport

open Cslib Turing.MultiTapeTM
open Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.Retry (mean mean_const)
open Lottery.AddressSampler (rank)
open ConditionalHKR (tape matched public_reply)
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

private theorem fair {n : ℕ} (x : Fin n → Bool) :
    (mean fun t : Fin (2 ^ n) ↦ if tape t = List.ofFn x then 1 else 0) =
      1 / (2 ^ n : ℝ) := by
  simp only [tape, List.ofFn_inj, mean, ← Equiv.apply_eq_iff_eq (rank n), Equiv.apply_symm_apply]
  simp

theorem matched_eq (S : Setup P bits) (W : Wire P) (z : ℕ) :
    matched S W bits Prod.snd z = 1 / (2 ^ bits z : ℝ) := by
  exact (congrArg mean (funext fun i ↦ fair (S.e z (Copies.pairAt S z i).2))).trans
    (mean_const (by positivity) _)

private theorem power_lt {z d b : ℕ} {e : ℝ≥0} (small : (z : ℝ≥0) ^ d * e < 1)
    (bound : 1 / (2 ^ b : ℝ) ≤ (e : ℝ)) : z ^ d < 2 ^ b := by
  have h : (z : ℝ) ^ d * (e : ℝ) < 1 := by exact_mod_cast small
  have ht := (mul_le_mul_of_nonneg_left bound (show 0 ≤ (z : ℝ) ^ d by positivity)).trans_lt h
  rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity), one_mul] at ht
  exact_mod_cast ht

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem inverse_small (p : Inputs S W m q r) (hk : HKR S W) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z, 0 < bits z → 1 / (2 ^ bits z : ℝ) ≤ (ε z : ℝ) := by
  obtain ⟨ε, hε, h⟩ := public_reply p hk p.size.secret
    (f := Prod.snd) (ComputableInPolyTime.snd _ _)
  exact ⟨ε, hε, fun z pos ↦ (matched_eq S W z).symm.le.trans (h z pos)⟩

theorem eventually_lt_pow (p : Inputs S W m q r) (hk : HKR S W)
    {f : ℕ → ℕ} (hf : PolyBound f) :
    ∀ᶠ z in Filter.atTop, 0 < bits z → f z < 2 ^ bits z := by
  obtain ⟨ε, hε, h⟩ := inverse_small p hk
  obtain ⟨d, a, ha⟩ := hf
  obtain ⟨b, hb⟩ := (Cslib.Crypto.negligible_iff ε).mp hε d 1 zero_lt_one
  exact Filter.eventually_atTop.mpr ⟨max a b, fun z hz pos ↦
    (ha z (max_le_iff.mp hz).1).trans_lt (power_lt (hb z (max_le_iff.mp hz).2) (h z pos))⟩

theorem zero_of_poly (p : Inputs S W m q r) (hk : HKR S W)
    (h : PolyBound (fun z ↦ 2 ^ bits z)) : ∀ᶠ z in Filter.atTop, bits z = 0 :=
  (eventually_lt_pow p hk h).mono fun _ bad ↦
    Nat.eq_zero_of_not_pos fun pos ↦ (lt_irrefl _ (bad pos))

#print axioms fair
#print axioms matched_eq
#print axioms power_lt
#print axioms inverse_small
#print axioms eventually_lt_pow
#print axioms zero_of_poly

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.WidthSupport

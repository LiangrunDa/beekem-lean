import Scratch.BeeKEMPPT.PadTranslation
noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

open Finset
variable {P : ℕ → Suite} {bits m q r D N copies : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Projection.Stages σ}

variable (S : Setup P bits) (W : Wire P) (H : ∀ z, Payload (P z) (copies z) (bits z))
    (A : Projection.Stages σ) (D N u : ℕ → ℕ) (z : ℕ)

def profile (d : Tail (copies z) (bits z)) :=
  energy (setup S H) (wire S H W) (lifted bits D N copies A) u z
    (select (origin (copies z) (bits z))) (select d)

theorem profile_eq (k j : Bits (width (copies z) (bits z))) :
    energy (setup S H) (wire S H W) (lifted bits D N copies A) u z k j =
      profile S W H A D N u z (delta k j) := by
  unfold profile energy
  refine expect_congr rfl fun x _ ↦ expect_congr rfl fun t _ ↦ expect_congr rfl fun a _ ↦ ?_
  exact congrArg (· ^ 2) (bias_moved S W H A D N z _ _ _ _ _ (delta_select (delta k j)).symm x t)

theorem profile_pos (d : Tail (copies z) (bits z)) :
    0 ≤ profile S W H A D N u z d := positive _ _ _ _ _

theorem diagonal_profile :
    diagonal (setup S H) (wire S H W) (lifted bits D N copies A) u z =
      profile S W H A D N u z (origin (copies z) (bits z)) := by
  unfold diagonal
  simp_rw [profile_eq S W H A D N u z,delta,shift_self,Fintype.expect_const]

theorem bulk_profile :
    bulk (setup S H) (wire S H W) (lifted bits D N copies A) u z =
      𝔼 d, profile S W H A D N u z d := by
  unfold bulk
  simp_rw [profile_eq S W H A D N u z,uniform_delta,Fintype.expect_const]

section Finite
variable {n b : ℕ}

theorem tail_card : Fintype.card (Tail n b) = 2 ^ (n*b) := by
  simp only [Tail,IdealSecret.Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_mul,
    Nat.mul_comm b n]

theorem fee (f : Tail n b → ℝ) (pos : ∀ d, 0 ≤ f d) :
    f (origin n b) ≤ (2 : ℝ)^(n*b) * (𝔼 d, f d) := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_pow,← tail_card,
    Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity)]
  exact single_le_sum (f := f) (fun d _ ↦ pos d) (mem_univ _)

def atom (n b : ℕ) (a : ℝ) (d : Tail n b) : ℝ :=
  if origin n b = d then a else 0

theorem atom_mean (a : ℝ) :
    (𝔼 d, atom n b a d) = a / (2:ℝ)^(n*b) := by
  rw [Fintype.expect_eq_sum_div_card,tail_card]
  simp [atom]

theorem cost (c : ℝ)
    (test : ∀ f : Tail n b → ℝ, (∀ d, 0 ≤ f d ∧ f d ≤ 1) →
      f (origin n b) ≤ c * (𝔼 d, f d)) :
    (2 : ℝ)^(n*b) ≤ c := by
  have h := test (atom n b 1) (by intro d; unfold atom; split <;> simp)
  rw [atom_mean, show atom n b 1 (origin n b) = 1 by simp [atom],← mul_div_assoc,mul_one,
    le_div_iff₀ (by positivity),one_mul] at h
  exact h

end Finite

theorem profile_le :
    diagonal (setup S H) (wire S H W) (lifted bits D N copies A) u z ≤
    (2 : ℝ)^((copies z)*(bits z)) *
      bulk (setup S H) (wire S H W) (lifted bits D N copies A) u z := by
  rw [diagonal_profile,bulk_profile]
  exact fee _ (profile_pos S W H A D N u z)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end

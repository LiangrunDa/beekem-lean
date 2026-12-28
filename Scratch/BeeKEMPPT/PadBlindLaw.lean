import Scratch.BeeKEMPPT.PadBlind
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

theorem slide {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (f : I → J → K → L → ℝ) :
    (𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, f i j k l) = 𝔼 j, 𝔼 k, 𝔼 l, 𝔼 i, f i j k l := by
  rw [expect_comm]
  refine expect_congr rfl fun j _ ↦ ?_
  rw [expect_comm]
  exact expect_congr rfl fun _ _ ↦ expect_comm _ _ _

def reference (n : ℕ) : ℝ :=
  𝔼 x : Tape S z, 𝔼 ω : Bits (u z), 𝔼 d, (base S W A D N z n (List.ofFn ω) x d) ^ 2

theorem bulk_blind :
    bulk (setup S H) (wire S H W) (lifted bits D N copies A) u z =
      reference S W A D N u z (copies z) := by
  unfold bulk energy
  let f := fun x : Tape S z ↦
    𝔼 ω : Bits (u z), 𝔼 d, (base S W A D N z (copies z) (List.ofFn ω) x d)^2
  suffices eq : ∀ k : Bits (width (copies z) (bits z)),
      (𝔼 j, energy (setup S H) (wire S H W) (lifted bits D N copies A) u z k j) =
        𝔼 x, f x by
    unfold energy at eq
    simp_rw [eq,Fintype.expect_const]
    rfl
  intro k
  unfold energy
  rw [slide]
  refine Eq.trans ?_ (Record.first_mean (copies z) (S.pairs z).length f)
  refine expect_congr rfl fun x _ ↦ ?_
  refine Eq.trans ?_ (Fintype.expect_const (ι := Coins (setup S H) z) _)
  refine expect_congr rfl fun t _ ↦ expect_congr rfl fun ω _ ↦ ?_
  exact blind S W H A D N z (List.ofFn ω) k x t (· ^ 2)

theorem at_zero (x : Tape (setup S H) z) (t : Coins (setup S H) z) (ω : Word)
    (k : Bits (width (copies z) (bits z))) :
    bias (setup S H) (wire S H W) (lifted bits D N copies A) z ω k k x t =
      base S W A D N z (copies z) ω (first S H z x) (payloadAt S H z x t) := by
  rw [bias_payload,delta,shift_self]
  have neutral (d : Tail (copies z) (bits z)) :
      shift (origin (copies z) (bits z)) d = d := by
    funext i j
    simp [shift,add,origin]
  rw [neutral]

theorem diagonal_payload :
    diagonal (setup S H) (wire S H W) (lifted bits D N copies A) u z =
      𝔼 x, 𝔼 t, 𝔼 ω : Bits (u z), (base S W A D N z (copies z) (List.ofFn ω)
        (first S H z x) (payloadAt S H z x t)) ^ 2 := by
  simp only [diagonal,energy,at_zero,Fintype.expect_const]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end

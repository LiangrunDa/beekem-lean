import Scratch.BeeKEMPPT.Research.matrix.ScalarGrid
import Scratch.BeeKEMPPT.Research.matrix.ScalarClean

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Rectangle.Grid
open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped NNReal

theorem mixed_bound {X Y : Type} (g : X → Y → ℝ) (x : X × X) (y : Y × Y)
    (bound : ∀ a b, g a b ∈ Set.Icc 0 1) : |mixed g x y| ≤ 1 := by
  have lim (u : X) : |g u y.1 - g u y.2| ≤ 1 := by
    have a := bound u y.1
    have b := bound u y.2
    rw [Set.mem_Icc] at a b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [mixed, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [lim x.1,lim x.2,abs_sub (g x.1 y.1 - g x.1 y.2) (g x.2 y.1 - g x.2 y.2)]

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {D : Setup P bits} {W : Wire P}
    (p : Inputs D W m q r) (Z : Test → Bool) (d : ℕ → ℕ)

theorem H_bound {a b : ℕ} (z : ℕ) (w : Word)
    (u : Tape a b (bits z) (D.pairs z).length (D.coins z).length)
    (i k : Fin a) (j l : Fin b) :
    |H (D.key z) (fun t ↦ ((D.pairs z).run t).value)
      (fun t ↦ ((D.coins z).run t).value) (observe D W Z z w) u i k j l| ≤ 1 := by
  unfold H
  refine mixed_bound _ _ _ fun _ _ ↦ ?_
  unfold observe
  split <;> simp

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include p in
theorem joint_iff (time : Time Z) (len : ComputableInPolyTime d encUnary encUnary)
    (hk : HKR D W) (se : SingleCPA D W)
    (a b : ℕ → ℕ) (ha : ∀ z, 0 < a z) (hb : ∀ z, 0 < b z) :
    Crypto.Negligible (fun z ↦ ‖mean D W Z d z‖₊) ↔
      Crypto.Negligible (fun z ↦ ‖joint D W Z d z (a z) (b z)‖₊) := by
  rw [mean_iff p Z d time len hk se]
  have eq : (fun z ↦ joint D W Z d z (a z) (b z)) = correlation D W Z d :=
    funext fun z ↦ joint_eq D W Z d z (ha z) (hb z)
  rw [← eq]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Rectangle.Grid

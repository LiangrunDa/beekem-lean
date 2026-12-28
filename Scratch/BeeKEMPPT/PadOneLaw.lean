import Scratch.BeeKEMPPT.PadOne
noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

open Finset
variable {P : ℕ → Suite} {bits m q r D N copies : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Projection.Stages σ}

theorem one_contrast (S : Setup P bits) (W : Wire P) (Z : Scalar.Test → Bool) (z : ℕ) (ω : Word)
    (coin : Bits (S.coins z).length → (P z).Coins)
    (a f p q : (P z).PK × (P z).SK) (t : Bits (S.coins z).length) :
    Record.contrast (S.key z ((P z).share q.1 p.2))
      (Record.chosen coin (Projection.model S W (one Z) z 1 1 ω id) q.1 p.1
        (fun _ ↦ a) (fun _ ↦ f) p.2 (fun _ ↦ t)) =
    Record.trial (S.key z) coin (Scalar.observe S W Z z ω) a f p q t := by
  simp only [Record.contrast,one_read,Equiv.symm_apply_apply,Record.trial]

theorem rearrange {I : Type} [Fintype I] (f : I → I → I → I → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, f a b c d) = 𝔼 c, 𝔼 d, 𝔼 a, 𝔼 b, f a b c d := by
  calc
    _ = 𝔼 a, 𝔼 c, 𝔼 b, 𝔼 d, f a b c d := expect_congr rfl fun _ _ ↦ expect_comm _ _ _
    _ = 𝔼 c, 𝔼 a, 𝔼 b, 𝔼 d, f a b c d := expect_comm _ _ _
    _ = 𝔼 c, 𝔼 a, 𝔼 d, 𝔼 b, f a b c d :=
      expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ expect_comm _ _ _
    _ = _ := expect_congr rfl fun _ _ ↦ expect_comm _ _ _

abbrev unit : ℕ → ℕ := fun _ ↦ 1

theorem gap_one (S : Setup P bits) (W : Wire P) (Z : Scalar.Test → Bool) (z : ℕ) (ω : Word) :
    Projection.gap S W unit unit (one Z) z ω id = Scalar.raw S W Z z ω := by
  unfold Scalar.raw Record.oneMean
  rw [rearrange]
  unfold Projection.gap Record.manyMean Record.selected
  refine expect_congr rfl fun x _ ↦ expect_congr rfl fun y _ ↦ ?_
  symm
  refine Fintype.expect_equiv (Equiv.funUnique (Fin 1) (Bits (S.pairs z).length)).symm _ _
    fun a ↦ ?_
  refine Fintype.expect_equiv (Equiv.funUnique (Fin 1) (Bits (S.pairs z).length)).symm _ _
    fun f ↦ ?_
  refine Fintype.expect_equiv (Equiv.funUnique (Fin 1) (Bits (S.coins z).length)).symm _ _
    fun t ↦ ?_
  exact (one_contrast S W Z z ω _ _ _ _ _ t).symm

theorem mean_one (S : Setup P bits) (W : Wire P) (Z : Scalar.Test → Bool) (z : ℕ)
    (u : ℕ → ℕ) :
    Projection.mean S W unit unit (one Z) u z id = Scalar.mean S W Z u z :=
  expect_congr rfl fun _ _ ↦ gap_one S W Z z _

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end

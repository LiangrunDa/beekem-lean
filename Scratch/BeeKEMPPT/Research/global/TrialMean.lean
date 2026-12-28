import Scratch.BeeKEMPPT.Research.global.TrialTape

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTape

open IdealSecret Live PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Original (pair coin)
open scoped BigOperators

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type}

theorem total (S : Setup P bits) (W : Wire P) (m q h r D N : ℕ → ℕ)
    (A : Indexed.Family σ) (hd : ∀ z, 0 < N z → 0 < D z) (z k : ℕ) :
    Indexed.total S W D N q (length S m q h r) A hd z k =
      𝔼 a : Bits (r z), ∑ j : Wide.Slot (q z),
      𝔼 w : Record.Original.Trial S z (m z) (q z) (h z),
      𝔼 t : Bits (S.pairs z).length, 𝔼 u : Bits (S.pairs z).length,
        Record.selected (S.key z) (pair S z) (coin S z)
          (Projection.model S W (A k j.val) z (D z) (N z) (join S z a w) (hd z))
          (pair S z t).1 (pair S z u).1 (pair S z u).2 := by
  unfold Indexed.total
  rw [expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold Projection.mean
  refine (mean S m q h r z
    (fun v => Projection.gap S W D N (A k i.val) z v (hd z))).trans ?_
  refine expect_congr rfl fun a _ => expect_congr rfl fun w _ => ?_
  unfold Projection.gap Record.manyMean
  rw [expect_comm]
  rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTape

import Scratch.BeeKEMPPT.Research.global.ScalarScore

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Projection

open IdealSecret PPT
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type}

def gap (S : Setup P bits) (W : Wire P) (D N : ℕ → ℕ) (A : Stages σ)
    (z : ℕ) (ω : Word) (hd : 0 < N z → 0 < D z) : ℝ :=
  Record.manyMean (S.key z) (fun t => ((S.pairs z).run t).value)
    (fun t => ((S.coins z).run t).value) (model S W A z (D z) (N z) ω hd)

def mean (S : Setup P bits) (W : Wire P) (D N : ℕ → ℕ) (A : Stages σ) (r : ℕ → ℕ)
    (z : ℕ) (hd : 0 < N z → 0 < D z) : ℝ :=
  𝔼 u : Bits (r z), gap S W D N A z (List.ofFn u) hd

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Projection

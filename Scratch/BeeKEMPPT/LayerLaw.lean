import Scratch.BeeKEMPPT.LayerMean

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal

set_option synthInstance.maxSize 1160
set_option maxHeartbeats 600000

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type}

abbrev Before (S : Setup P bits) (N L : ℕ → ℕ) (z : ℕ) :=
  Bits (L z) × Tail (N z) (S.pairs z).length

abbrev Holding (S : Setup P bits) (N : ℕ → ℕ) (z : ℕ) {d : ℕ} (b : Fin d → Bool) :=
  TrialTrace.Seed S z × ({j : Fin d // b j = true} →
    Layer (N z) (S.pairs z).length (S.coins z).length)

abbrev Draw (S : Setup P bits) (N : ℕ → ℕ) (z : ℕ) {d : ℕ} (b : Fin d → Bool) :=
  Fresh b (N z) (S.pairs z).length (S.coins z).length

abbrev Family (S : Setup P bits) (N L : ℕ → ℕ) (z : ℕ) {d : ℕ} (b : Fin d → Bool) :=
  Before S N L z → Holding S N z b → Draw S N z b → TrialTrace.Seed S z → ℝ

variable (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
    (z k : ℕ) (b : Fin (D z) → Bool)

def actual : Family S N L z b := fun θ r f y =>
  let t := (divide b (N z) (S.pairs z).length (S.coins z).length).symm ((θ.2,r.2),f)
  𝔼 v, TrialTrace.arm S W D N q A z k (List.ofFn θ.1) r.1 r.1 y t v

def mean {B C F Y : Type} [Fintype B] [Fintype C] [Fintype F] [Fintype Y]
    (s : B → C → F → Y → ℝ) : ℝ :=
  𝔼 θ, 𝔼 r, 𝔼 d, 𝔼 y, s θ r d y

theorem law : TrialTrace.diagonal S W D N q L A z k = mean (actual S W D N q L A z k b) := by
  unfold TrialTrace.diagonal mean
  conv_rhs => rw [uniform_product]
  refine expect_congr rfl fun ω _ => ?_
  conv_rhs =>
    enter [2, old]
    rw [uniform_product]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [expect_comm, average b (N z) (S.pairs z).length (S.coins z).length, uniform_product]
  refine expect_congr rfl fun old _ => expect_congr rfl fun rest _ => ?_
  rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit
end

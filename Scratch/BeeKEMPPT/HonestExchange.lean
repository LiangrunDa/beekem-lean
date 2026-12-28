import Scratch.BeeKEMPPT.HonestCharge

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.HonestSource

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open Lottery.AddressSampler (rank)
open TrialTrace (retry)
open scoped BigOperators NNReal

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ}

abbrev SeedOf (S : Setup P bits) (z : ℕ) := TrialTrace.Seed S z
abbrev Weight (S : Setup P bits) (D N q L : ℕ → ℕ) (z : ℕ) :=
  SeedOf S z → Bits (L z) → SeedOf S z → Bits (tapeLength S D N z) → Wide.Slot (q z) → ℝ

def avg {z : ℕ} (f : Weight S D N q L z) :=
  𝔼 y, 𝔼 ω, 𝔼 b, 𝔼 t, ∑ i, f y ω b t i

def one {z : ℕ} : Weight S D N q L z := fun _ _ _ _ _ ↦ 1

theorem transpose {I : Type} [Fintype I] (f : I → I → ℝ) :
    (𝔼 b, 𝔼 c, (f b c + f c b) / 2) = 𝔼 b, 𝔼 c, f b c := by
  simp only [← expect_div,expect_add_distrib]
  rw [expect_comm (f := fun b c ↦ f c b)]
  ring

theorem split {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (a : Bool) (f : I → Bool) (g : J → Bool) :
    (𝔼 u, Indexed.diff (a,g u)) - (𝔼 c, Indexed.diff (a,f c)) =
      𝔼 c, 𝔼 u, Indexed.diff (f c,g u) := by
  simp only [Indexed.diff,expect_sub_distrib,Fintype.expect_const]
  ring

section

variable (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
  (z k : ℕ)

def score : Weight S D N q L z := fun y ω b t i ↦
  let f := test S W D N A z (List.ofFn ω) y b t k i.val
  𝔼 v, Indexed.diff (f (mark S z y b),f v)

def move (y : SeedOf S z) (ω : Bits (L z)) (b : SeedOf S z)
    (t : Bits (tapeLength S D N z)) (i : Wide.Slot (q z)) (c : SeedOf S z) :=
  let f := test S W D N A z (List.ofFn ω) y b t k i.val
  Indexed.diff (f (mark S z y b),f (mark S z y c))

def exchange (w : Weight S D N q L z) : Weight S D N q L z := fun y ω b t i ↦
  𝔼 c, (w y ω b t i * move S W D N q L A z k y ω b t i c +
         w y ω c t i * move S W D N q L A z k y ω c t i b) / 2

theorem exchange_eq (w : Weight S D N q L z) :
    avg (exchange S W D N q L A z k w) =
    avg (S := S) (D := D) (N := N) (q := q) (L := L) (z := z) (fun y ω b t i ↦
      w y ω b t i * 𝔼 c, move S W D N q L A z k y ω b t i c) := by
  unfold avg exchange
  refine expect_congr rfl fun y _ ↦ expect_congr rfl fun ω _ ↦ ?_
  conv_lhs => rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun t _ ↦ ?_
  simp only [expect_sum_comm,mul_expect]
  exact sum_congr rfl fun i _ ↦ transpose
    (fun b c ↦ w y ω b t i * move S W D N q L A z k y ω b t i c)

theorem identity (w : Weight S D N q L z) :
    avg (w * score S W D N q L A z k) - avg (exchange S W D N q L A z k w) =
      avg (S := S) (D := D) (N := N) (q := q) (L := L) (z := z) (fun y ω b t i ↦
        w y ω b t i * drift S W D N A z (List.ofFn ω) y b t k i.val) := by
  rw [exchange_eq]
  simp only [avg,Pi.mul_apply,← expect_sub_distrib,← sum_sub_distrib,← mul_sub]
  refine expect_congr rfl fun y _ ↦ expect_congr rfl fun ω _ ↦
    expect_congr rfl fun b _ ↦ expect_congr rfl fun t _ ↦ sum_congr rfl fun i _ ↦ ?_
  refine congrArg (_ * ·) ?_
  let f := test S W D N A z (List.ofFn ω) y b t k i.val
  exact split (f (mark S z y b)) (fun c ↦ f (mark S z y c)) f

theorem error (w : Weight S D N q L z) (limit : ∀ y ω b t i, |w y ω b t i| ≤ 1) :
    |avg (w * score S W D N q L A z k) - avg (exchange S W D N q L A z k w)| ≤
      charge S W D N q L A z k := by
  rw [identity]
  unfold avg charge
  refine (abs_expect_le _ _).trans (expect_le_expect fun y _ ↦
    (abs_expect_le _ _).trans (expect_le_expect fun ω _ ↦
      (abs_expect_le _ _).trans (expect_le_expect fun b _ ↦
        (abs_expect_le _ _).trans (expect_le_expect fun t _ ↦
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)))))
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (limit _ _ _ _ _)

end

end Proofs.BeeKEM.Security.ScalarTransfer.Product.HonestSource
end

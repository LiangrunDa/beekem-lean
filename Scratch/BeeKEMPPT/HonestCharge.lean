import Scratch.BeeKEMPPT.HonestSource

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

section

variable (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
  (z k : ℕ)

def charge : ℝ :=
  𝔼 y, 𝔼 ω : Bits (L z), 𝔼 b, 𝔼 t, ∑ i : Wide.Slot (q z),
    |drift S W D N A z (List.ofFn ω) y b t k i.val|

theorem abs_le {I J K T : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype T]
    [Nonempty I] [Nonempty J] [Nonempty K] [Nonempty T]
    (f : I → J → K → T → ℝ) (ε : ℝ≥0)
    (good : (𝔼 i, 𝔼 j, 𝔼 k, 𝔼 t, (f i j k t)^2) ≤ (ε : ℝ)) :
    (𝔼 i, 𝔼 j, 𝔼 k, 𝔼 t, |f i j k t|) ≤ (NNReal.sqrt ε : ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← NNReal.coe_pow,NNReal.sq_sqrt]
  refine le_trans ?_ good
  refine (TrialTrace.mean_sq _).trans (expect_le_expect fun i _ ↦
    (TrialTrace.mean_sq _).trans (expect_le_expect fun j _ ↦
      (TrialTrace.mean_sq _).trans (expect_le_expect fun k _ ↦
        (TrialTrace.mean_sq _).trans (expect_le_expect fun t _ ↦ ?_))))
  exact (sq_abs _).le

theorem price (ε : ℝ≥0)
    (sq : ∀ i, i ≤ q z →
      (𝔼 y, 𝔼 ω : Bits (L z), 𝔼 b, 𝔼 t, (drift S W D N A z (List.ofFn ω) y b t k i)^2)
        ≤ (ε : ℝ)) :
    charge S W D N q L A z k ≤ ((q z+1 : ℕ) : ℝ) * (NNReal.sqrt ε : ℝ) := by
  unfold charge
  simp only [expect_sum_comm]
  refine le_trans (b := ∑ _i : Wide.Slot (q z), (NNReal.sqrt ε : ℝ))
    (sum_le_sum fun i _ ↦ abs_le _ _ (sq i.val (Nat.lt_succ_iff.mp i.isLt))) ?_
  simp only [sum_const,card_univ,Wide.Slot,Fintype.card_fin,nsmul_eq_mul,le_refl]

end

variable
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem small (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    ∃ ε : ℕ → ℝ≥0, Crypto.Negligible ε ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 → charge S W D N q L A z k ≤ ε z := by
  obtain ⟨δ,h,hδ⟩ := slot_small p hk ht hD hN hL
  have poly := (unary_add' p.size.queries (.const 1)).polynomiallyBounded
  refine ⟨_, h.sqrt.polynomiallyBounded_mul poly,?_⟩
  intro z k lo hi
  rw [NNReal.coe_mul,NNReal.coe_natCast]
  exact price S W D N q L A z k (δ z) fun i ↦ hδ z k i lo hi

end Proofs.BeeKEM.Security.ScalarTransfer.Product.HonestSource
end

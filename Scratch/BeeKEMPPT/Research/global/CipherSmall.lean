import Scratch.BeeKEMPPT.Research.moments.TrialPairClose
import Scratch.BeeKEMPPT.Research.global.CipherTotal

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal ENNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
variable {D N L : ℕ → ℕ} {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ}

def loss (q D N : ℕ → ℕ) (z : ℕ) := D z * N z * (q z+1) * (q z+1) * 16
def ceiling (q D N : ℕ → ℕ) (z : ℕ) :=
  let b := radix q D N z
  b*b*b*b*b

theorem loss_time (hq : ComputableInPolyTime q encUnary encUnary)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (loss q D N) encUnary encUnary :=
  let s := unary_add' hq (.const 1)
  unary_mul' (unary_mul' (unary_mul' (unary_mul' hD hN) s) s) (.const 16)

theorem ceiling_time (p : Inputs S W m q r)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (ceiling q D N) encUnary encUnary :=
  let b := radix_time p hD hN
  unary_mul' (unary_mul' (unary_mul' (unary_mul' b b) b) b) b

theorem sum_abs {n : ℕ} {f : Fin n → ℝ} {a : ℝ} (h : ∀ i, |f i| ≤ a) :
    |∑ i, f i| ≤ n * a := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_card_nsmul univ (fun i ↦ |f i|) a (fun i _ ↦ h i))

theorem total_bound (g : Run P bits σ) (p : Inputs g.S g.W m g.q r)
    (lo : 1 ≤ g.k) (hi : g.k ≤ g.q g.z+2) {δ : ℝ}
    (h : ∀ e n, 1 ≤ n → n ≤ ceiling g.q g.D g.N g.z + 2 →
      |(machine g.S p.program g.D g.N g.q g.L g.A e).gap g.S p.program g.z n| ≤ δ) :
    |g.cipherTotal| ≤ (loss g.q g.D g.N g.z : ℝ) * δ := by
  rw [total_eq]
  have heq : (loss g.q g.D g.N g.z : ℝ) * δ =
      g.D g.z * ((g.N g.z : ℝ) * (((g.q g.z + 1 : ℕ) : ℝ) *
        (((g.q g.z + 1 : ℕ) : ℝ) * (16*δ)))) := by
    unfold loss
    push_cast
    ring
  rw [heq]
  refine sum_abs fun j ↦ sum_abs fun v ↦ sum_abs fun a ↦ sum_abs fun i ↦ diff4_bound fun e ↦ ?_
  let b := radix g.q g.D g.N g.z
  have hk : g.k < b := by unfold b radix; omega
  have hi' : i.val < b := by unfold b radix; omega
  have ha : a.val < b := by unfold b radix; omega
  have hj : j.val < b := by unfold b radix; omega
  have hv : v.val < b := by unfold b radix; omega
  let n := position b g.k i.val a.val j.val v.val
  rw [← gap_eq g p i a j v e n (read_position hk hi' ha hj v.val)]
  apply h
  · exact lo.trans (Nat.le_add_right _ _)
  exact (position_lt hk hi' ha hj hv).le.trans (Nat.le_add_right _ _)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

theorem abs_small (p : Inputs S W m q r) (se : SingleCPA S W) (ht : Indexed.Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    Upper q (fun z k ↦ |(Run.mk S W D N q L A z k).cipherTotal|) := by
  have has := fun e ↦ Single.small (machine S p.program D N q L A e) p se
    (machine_fast p ht hD hN hL e) (machine_honest p D N L A e) (ceiling_time p hD hN)
  choose ε neg small using has
  have hε := Cslib.Crypto.Negligible.sum univ (ε := ε) (fun e _ ↦ neg e)
  have hl := (loss_time p.size.queries hD hN).polynomiallyBounded
  refine ⟨_, hε.polynomiallyBounded_mul hl, ?_⟩
  intro z k lo hi
  rw [NNReal.coe_mul,NNReal.coe_natCast]
  refine total_bound (Run.mk S W D N q L A z k) p lo hi ?_
  intro e n lower upper
  refine (small e z n lower upper).trans (NNReal.coe_le_coe.mpr ?_)
  exact (single_le_sum (f := ε) (fun _ _ ↦ zero_le) (mem_univ e)) z

theorem total_small (p : Inputs S W m q r) (se : SingleCPA S W)
    {A : Indexed.Family TrialRun.Memory} (ht : Indexed.Time TrialRun.memCode A) :
    Upper q (fun z k ↦ (original S W m q r A z k).cipherTotal) :=
  upper_of_abs (abs_small p se ht p.size.height (TrialTape.count_time p p.size.height)
    (TrialTape.length_time p p.size.height))

#print axioms total_bound
#print axioms abs_small
#print axioms total_small

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher

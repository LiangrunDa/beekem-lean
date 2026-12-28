import Scratch.BeeKEMPPT.Research.global.CipherMean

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

namespace Mean

def loss (q D N : ℕ → ℕ) (z : ℕ) := D z * N z * (q z + 1) * 4

theorem loss_time (hq : ComputableInPolyTime q encUnary encUnary)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (loss q D N) encUnary encUnary :=
  unary_mul' (unary_mul' (unary_mul' hD hN) (unary_add' hq (.const 1))) (.const 4)

theorem total_bound (g : Run P bits σ) (p : Inputs g.S g.W m g.q r)
    (lo : 1 ≤ g.k) (hi : g.k ≤ g.q g.z+2) {δ : ℝ}
    (h : ∀ b y n, 1 ≤ n → n ≤ ceiling (grow g.q) g.D g.N g.z + 2 →
      |(machine g.S p.program g.D g.N (grow g.q) g.L (anchor g.q g.A) (true,true,b,y)).gap
        g.S p.program g.z n| ≤ δ) :
    |value g| ≤ (loss g.q g.D g.N g.z : ℝ) * δ := by
  rw [value_eq]
  have heq : (loss g.q g.D g.N g.z : ℝ) * δ =
      g.D g.z * ((g.N g.z : ℝ) * (((g.q g.z + 1 : ℕ) : ℝ) * (4*δ))) := by
    unfold loss
    push_cast
    ring
  rw [heq]
  refine sum_abs fun j ↦ sum_abs fun v ↦ sum_abs fun a ↦ diff2_bound fun b y ↦ ?_
  let B := radix (grow g.q) g.D g.N g.z
  have hk : g.k < B := by unfold B radix grow; omega
  have ht : (terminal g).val < B := by
    change g.q g.z + 1 < B
    unfold B radix grow
    omega
  have ha : (lift g a).val < B := by
    change a.val < B
    unfold B radix grow
    omega
  have hj : j.val < B := by unfold B radix grow; omega
  have hv : v.val < B := by unfold B radix grow; omega
  let n := position B g.k (terminal g).val (lift g a).val j.val v.val
  erw [← gap_eq (ext g) (inputs p) (terminal g) (lift g a) j v (true,true,b,y) n
    (read_position hk ht ha hj v.val)]
  apply h
  · exact lo.trans (Nat.le_add_right _ _)
  exact (position_lt hk ht ha hj hv).le.trans (Nat.le_add_right _ _)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

theorem abs_small (p : Inputs S W m q r) (se : SingleCPA S W) (ht : Indexed.Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    Upper q (fun z k ↦ |value (Run.mk S W D N q L A z k)|) := by
  have ht' := time p.size.queries ht
  have has := fun b : Bool × Bool ↦
    let e : Flags := (true,true,b)
    Single.small (machine S p.program D N (grow q) L (anchor q A) e) (inputs p) se
      (machine_fast (inputs p) ht' hD hN hL e)
      (machine_honest (inputs p) D N L (anchor q A) e) (ceiling_time (inputs p) hD hN)
  choose ε neg small using has
  have hε := Cslib.Crypto.Negligible.sum univ (ε := ε) (fun e _ ↦ neg e)
  have hl := (loss_time p.size.queries hD hN).polynomiallyBounded
  refine ⟨_, hε.polynomiallyBounded_mul hl, ?_⟩
  intro z k lo hi
  rw [NNReal.coe_mul,NNReal.coe_natCast]
  refine total_bound (Run.mk S W D N q L A z k) p lo hi ?_
  intro b y n lower upper
  refine (small (b,y) z n lower upper).trans (NNReal.coe_le_coe.mpr ?_)
  exact (single_le_sum (f := ε) (fun _ _ ↦ zero_le) (mem_univ (b,y))) z

theorem total_small (p : Inputs S W m q r) (se : SingleCPA S W)
    {A : Indexed.Family TrialRun.Memory} (ht : Indexed.Time TrialRun.memCode A) :
    Upper q (fun z k ↦ |value (original S W m q r A z k)|) :=
  abs_small p se ht p.size.height (TrialTape.count_time p p.size.height)
    (TrialTape.length_time p p.size.height)

#print axioms total_bound
#print axioms abs_small
#print axioms total_small

end Mean
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher

import Scratch.BeeKEMPPT.Research.global.CipherScore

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

def diff2 (f : Bool → Bool → ℝ) : ℝ :=
  (f true true - f true false) - (f false true - f false false)

def diff4 (f : Flags → ℝ) : ℝ :=
  diff2 fun b y ↦ diff2 fun c z ↦ f (b,y,c,z)

theorem diff4_expect {I : Type} [Fintype I] (f : I → Flags → ℝ) :
    diff4 (fun e ↦ 𝔼 i, f i e) = 𝔼 i, diff4 (f i) := by
  simp only [diff4,diff2,expect_sub_distrib]

theorem diff4_mul (f h : Bool → Bool → ℝ) :
    diff4 (fun e ↦ f e.1 e.2.1 * h e.2.2.1 e.2.2.2) = diff2 f * diff2 h := by
  simp only [diff4,diff2,← mul_sub,← sub_mul]

theorem diff2_bound {a : ℝ} {f : Bool → Bool → ℝ} (hf : ∀ x y, |f x y| ≤ a) :
    |diff2 f| ≤ 4 * a := by
  have hh (b : Bool) := (abs_sub _ _).trans (add_le_add (hf b true) (hf b false))
  exact (abs_sub _ _).trans ((add_le_add (hh true) (hh false)).trans_eq (by ring))

theorem diff4_bound {a : ℝ} {f : Flags → ℝ} (hf : ∀ e, |f e| ≤ a) :
    |diff4 f| ≤ 16 * a := by
  apply (diff2_bound (a := 4 * a) (f := fun b y ↦ diff2 fun c z ↦ f (b,y,c,z))
    (fun b y ↦ diff2_bound (fun c z ↦ hf (b,y,c,z)))).trans_eq
  ring

variable (g : Run P bits σ)

def change (f : g.Fixed) (j : Layer g) (v : Column g) (a : SlotAt g) (b y : Bool) : ℝ :=
  𝔼 t, 𝔼 u, 𝔼 k, 𝔼 w,
    (lastRead g f t u j v a k w b y true - lastRead g f t u j v a k w b y false)

theorem packetScore_eq (f : g.Fixed) (packet : Packet (P g.z) (g.D g.z) (g.N g.z)) :
    g.packetScore f packet =
      ∑ i, (one g f i true packet - one g f i false packet) := rfl

theorem signed_eq (f : g.Fixed) (d : g.Sample) :
    g.signed f d = ∑ i, diff2 (firstRead g f d i) := by
  unfold diff2
  rw [sum_sub_distrib]
  rfl

theorem external_eq (f : g.Fixed) (j : Layer g) (v : Column g) (b : Bool) :
    g.externalGap f (pickSeed g f b) j v =
      ∑ a, (change g f j v a b true - change g f j v a b false) := by
  simp only [Run.externalGap,Run.externalScore,packetScore_eq,change,lastRead,
    expect_sub_distrib,sum_sub_distrib,expect_sum_comm]
  abel

theorem external_diff (f : g.Fixed) (j : Layer g) (v : Column g) :
    g.externalGap f f.1 j v - g.externalGap f f.2.2.1 j v =
      ∑ a, diff2 (change g f j v a) := by
  simp only [diff2,sum_sub_distrib]
  exact congrArg₂ (· - ·) (external_eq g f j v true) (external_eq g f j v false) |>.trans
    (by simp only [sum_sub_distrib])

theorem item_eq (i a : SlotAt g) (j : Layer g) (v : Column g) :
    diff4 (item g i a j v) =
      𝔼 f, 𝔼 d, diff2 (firstRead g f d i) * diff2 (change g f j v a) := by
  have hi : item g i a j v = fun e ↦
      𝔼 f, 𝔼 d, firstRead g f d i e.1 e.2.1 * change g f j v a e.2.2.1 e.2.2.2 := by
    funext e
    simp only [item,change,← mul_expect]
  rw [hi]
  refine (diff4_expect (fun f e ↦ 𝔼 d, firstRead g f d i e.1 e.2.1 *
      change g f j v a e.2.2.1 e.2.2.2)).trans (expect_congr rfl fun f _ ↦ ?_)
  exact (diff4_expect (fun d e ↦ firstRead g f d i e.1 e.2.1 *
      change g f j v a e.2.2.1 e.2.2.2)).trans (expect_congr rfl fun d _ ↦
        diff4_mul (firstRead g f d i) (change g f j v a))

theorem total_eq :
    g.cipherTotal = ∑ j, ∑ v, ∑ a, ∑ i, diff4 (item g i a j v) := by
  simp only [Run.cipherTotal,external_diff,signed_eq,item_eq,mul_sum,sum_mul,expect_sum_comm]

#print axioms total_eq
#print axioms diff4_bound

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher

import Scratch.BeeKEMPPT.Research.matrix.PublicChoice

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open Lottery.AddressSampler (rank)
open scoped BigOperators NNReal Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ}

variable (g : Run P bits σ)

def wgap (y b : Bool) (c : g.Common) (s : Data g) : ℝ :=
  g.weight c * conditional g y b c s

theorem wadaptive (h : Inputs g.S g.W m q r) (y b : Bool)
    (hk : 1 ≤ g.k) (up : g.k ≤ g.q g.z+2) (select : g.Common → Data g) :
    (𝔼 c, (wgap g y b c (select c))^2) ≤ (factor g)^2 *
      ((Indexed.count (g.q g.z) : ℝ) * ((Indexed.count (g.D g.z + g.N g.z) : ℝ) *
        totalEnergy g h.program y b)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (adaptive g h y b hk up select) (sq_nonneg _))
  rw [mul_expect]
  refine expect_le_expect fun c _ ↦ ?_
  rw [wgap,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (g.signed_abs _ _) 2

def proxyMean (c : g.Common) (s : Data g) :=
  𝔼 d, 𝔼 k, g.weight c * (g.commonScene c d k).atSlot s.1 s.2.1 s.2.2 false

theorem proxyMean_eq (c : g.Common) (s : Data g) :
    proxyMean g c s =
      (wgap g true true c s - wgap g false true c s) -
      (wgap g true false c s - wgap g false false c s) := by
  simp only [proxyMean,combine,wgap,conditional,mul_expect,mul_sub,expect_sub_distrib]

theorem four_square (a b c d : ℝ) :
    ((a-b)-(c-d))^2 ≤ 4*((a^2+b^2)+(c^2+d^2)) := by
  nlinarith only [sq_nonneg (a+b),sq_nonneg (c+d),sq_nonneg ((a-b)+(c-d))]

theorem proxyMean_bound (select : g.Common → Data g) :
    (𝔼 c, (proxyMean g c (select c))^2) ≤
      4 * (((𝔼 c, (wgap g true true c (select c))^2) +
        (𝔼 c, (wgap g false true c (select c))^2)) +
        ((𝔼 c, (wgap g true false c (select c))^2) +
        (𝔼 c, (wgap g false false c (select c))^2))) := by
  simp only [← expect_add_distrib,mul_expect,proxyMean_eq]
  exact expect_le_expect fun _ _ ↦ four_square _ _ _ _

def selected (hd : 0 < g.N g.z → 0 < g.D g.z) (x : g.Site) (c : g.Common) : Data g :=
  ((g.commonScene c c.2.2.2.1 (fun _ ↦ false)).index hd x.1 x.2 false,x)

theorem baseline_eq (hd : 0 < g.N g.z → 0 < g.D g.z) (x : g.Site) (c : g.Common) :
    g.baselineMean hd c x = proxyMean g c (selected g hd x c) := rfl

#print axioms proxyMean_bound
#print axioms baseline_eq

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public

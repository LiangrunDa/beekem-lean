import Scratch.BeeKEMPPT.Research.matrix.PublicSmall
import Scratch.BeeKEMPPT.Research.fresh_probability.TrialChosen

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

def common (p : g.Fixed) (d : g.Sample) (a : g.PairSeed) (t : g.Sample) (u : Extra g) :
    g.Common :=
  (p,d,(g.unpack t).1,a,(g.unpack t).2.1,(g.unpack t).2.2,expanded g u)

theorem common_law (F : g.Common → ℝ) :
    (𝔼 c, F c) = 𝔼 p, 𝔼 d, 𝔼 a, 𝔼 t, 𝔼 u, F (common g p d a t u) := by
  conv_lhs => rw [uniform_product]
  refine expect_congr rfl fun p _ ↦ ?_
  conv_lhs => rw [uniform_product]
  refine expect_congr rfl fun d _ ↦ ?_
  conv_lhs => simp only [uniform_product]
  rw [expect_comm]
  refine expect_congr rfl fun a _ ↦ ?_
  exact (samples g (fun o f t u ↦ F (p,d,o,a,f,t,u))).symm

abbrev Data := Fin (g.D g.z) × g.Site

def conditional (y b : Bool) (c : g.Common) (s : Data g) : ℝ :=
  𝔼 d, 𝔼 k, delta g y b (g.commonScene c d k) s.2.2 s.1 s.2.1

theorem adaptive (h : Inputs g.S g.W m q r) (y b : Bool)
    (hk : 1 ≤ g.k) (up : g.k ≤ g.q g.z+2) (select : g.Common → Data g) :
    (𝔼 c, (conditional g y b c (select c))^2) ≤
      (Indexed.count (g.q g.z) : ℝ) * ((Indexed.count (g.D g.z + g.N g.z) : ℝ) *
        totalEnergy g h.program y b) := by
  let F := fun (p : g.Fixed) (a : g.PairSeed) (t : g.Sample) (u : Extra g) ↦
    (Indexed.count (g.q g.z) : ℝ) * ((Indexed.count (g.D g.z + g.N g.z) : ℝ) *
      average (g.q g.z) (g.D g.z + g.N g.z) (pointGap g h.program y b a p t u))
  calc
    _ ≤ 𝔼 p, 𝔼 _ : g.Sample, 𝔼 a, 𝔼 t, 𝔼 u, F p a t u := by
      rw [common_law]
      refine expect_le_expect fun p _ ↦ expect_le_expect fun d _ ↦ expect_le_expect fun a _ ↦
        expect_le_expect fun t _ ↦ expect_le_expect fun u _ ↦ ?_
      let s := select (common g p d a t u)
      change (𝔼 w, 𝔼 k, delta g y b (scene g a p t u w k) s.2.2 s.1 s.2.1)^2 ≤ _
      rw [← gap_value g h y b a p t u s.2.2 s.1 s.2.1]
      apply dominate (g.q g.z) (g.D g.z + g.N g.z) (pointGap g h.program y b a p t u)
        hk up (Nat.le_of_lt_succ s.2.2.isLt) <;> omega
    _ = _ := by
      rw [expand]
      simp only [Fintype.expect_const,mul_expect]
      exact expect_comm _ _ _

#print axioms common_law
#print axioms adaptive

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public

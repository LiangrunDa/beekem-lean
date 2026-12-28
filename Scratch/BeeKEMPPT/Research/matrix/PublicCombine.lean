import Scratch.BeeKEMPPT.Research.matrix.PublicScore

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

theorem samples (F : g.Old → g.Focus → g.CoinTable → g.Fresh → ℝ) :
    (𝔼 t : g.Sample, 𝔼 u : Extra g, F (g.unpack t).1 (g.unpack t).2.1
      (g.unpack t).2.2 (expanded g u)) = 𝔼 o, 𝔼 f, 𝔼 t, 𝔼 u, F o f t u := by
  let H := fun w : g.Old × g.Focus × g.CoinTable ↦ 𝔼 u, F w.1 w.2.1 w.2.2 u
  refine (Fintype.expect_equiv g.unpack _ H ?_).trans ?_
  · intro t
    exact Fintype.expect_equiv (uniform (g.D g.z) (g.N g.z) (bits g.z)) _ _ fun _ ↦ rfl
  exact (uniform_product H).trans (expect_congr rfl fun o _ ↦ uniform_product (fun w ↦ H (o,w)))

theorem order (F : g.Scene → g.Sample → ℝ) :
    (𝔼 p, 𝔼 d, 𝔼 o, 𝔼 a, 𝔼 f, 𝔼 b, 𝔼 t, 𝔼 u, 𝔼 k,
      F ⟨p,o,f,t,u,a,b,k⟩ d) =
      𝔼 p, 𝔼 d, 𝔼 a, 𝔼 t, 𝔼 u, 𝔼 b, 𝔼 k, F (scene g a p t u b k) d := by
  refine expect_congr rfl fun p _ ↦ expect_congr rfl fun d _ ↦ ?_
  rw [expect_comm]
  refine expect_congr rfl fun a _ ↦ ?_
  refine Eq.trans ?_ (samples g (fun o f t u ↦ 𝔼 b, 𝔼 k, F ⟨p,o,f,t,u,a,b,k⟩ d)).symm
  refine expect_congr rfl fun o _ ↦ expect_congr rfl fun f _ ↦ ?_
  rw [expect_comm]
  exact expect_congr rfl fun _ _ ↦ expect_comm _ _ _

def weighted (C : Local) (y b : Bool)
    (i : Wide.Slot (g.q g.z)) (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :=
  𝔼 p, 𝔼 d, 𝔼 a, 𝔼 t, 𝔼 u,
    g.signed p d * pointGap g C y b a p t u g.k i.val j.val v.val

def rectangle (C : Local) (i : Wide.Slot (g.q g.z)) (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :=
  (weighted g C true true i j v - weighted g C false true i j v) -
  (weighted g C true false i j v - weighted g C false false i j v)

theorem total_eq (h : Inputs g.S g.W m q r) :
    g.publicTotal = ∑ j, ∑ v, ∑ i, rectangle g h.program i j v := by
  refine (order g (fun s d ↦ g.signed s.p d * s.gap false)).trans ?_
  simp only [Run.Scene.gap_sum,mul_sum,expect_sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ ?_
  simp only [rectangle,weighted,gap_value g h,combine,mul_sub,expect_sub_distrib,mul_expect]
  rfl

abbrev factor := 2 * ((g.q g.z + 1 : ℕ) : ℝ)

theorem square (C : Local) (y b : Bool)
    (i : Wide.Slot (g.q g.z)) (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :
    weighted g C y b i j v ^ 2 ≤ factor g ^ 2 *
      (𝔼 a, 𝔼 p, 𝔼 t, 𝔼 u, (pointGap g C y b a p t u g.k i.val j.val v.val)^2) := by
  let F := fun p a t u ↦ pointGap g C y b a p t u g.k i.val j.val v.val
  calc
    _ ≤ 𝔼 p, 𝔼 _ : g.Sample, 𝔼 a, 𝔼 t, 𝔼 u, factor g ^ 2 * (F p a t u)^2 := by
      unfold weighted
      refine (mean_sq _).trans (expect_le_expect fun p _ ↦ ?_)
      refine (mean_sq _).trans (expect_le_expect fun d _ ↦ ?_)
      refine (mean_sq _).trans (expect_le_expect fun a _ ↦ ?_)
      refine (mean_sq _).trans (expect_le_expect fun t _ ↦ ?_)
      refine (mean_sq _).trans (expect_le_expect fun u _ ↦ ?_)
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (g.signed_abs p d) 2
    _ = _ := by
      simp only [Fintype.expect_const,mul_expect]
      exact expect_comm _ _ _

#print axioms total_eq
#print axioms square

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public

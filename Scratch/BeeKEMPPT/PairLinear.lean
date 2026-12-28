import Scratch.BeeKEMPPT.PairVariance

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private Phase.Private.Window Levels.Family
open scoped NNReal ENNReal BigOperators Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000

namespace Run
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type} (g : Run P bits σ)

def atFixed (p : g.Fixed) (F : g.Scene → ℝ) : ℝ :=
  𝔼 o, 𝔼 a, 𝔼 f, 𝔼 b, 𝔼 t, 𝔼 u, 𝔼 k, F ⟨p,o,f,t,u,a,b,k⟩

theorem mean_key (p : g.Fixed) :
    (∑ j : Fin (g.D g.z), ∑ v : Fin (g.N g.z), 𝔼 t, 𝔼 u,
      g.keyChange p t u (j.val * g.N g.z + v.val)) =
      g.atFixed p (fun s => s.gap true) := by
  simp only [g.ordered_mean]
  unfold atFixed
  iterate 7
    rw [move_pair]
    refine expect_congr rfl fun _ _ => ?_
  simp only [ordered, Scene.gap, Scene.sub, ↓reduceIte, sum_sub_distrib, keySide]

theorem mean_cipher (p : g.Fixed) (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :
    (𝔼 t, 𝔼 u, g.cipherChange p t u (j.val * g.N g.z + v.val)) =
      g.externalGap p p.1 j v - g.externalGap p p.2.2.1 j v := by
  simp only [externalGap_eq,cipherChange,relative,payload,Bool.false_eq_true,
    ↓reduceIte,expect_sub_distrib]
  ring

theorem mean_fixed (p : g.Fixed) :
    (𝔼 t, g.signed p t) = g.atFixed p (fun s => s.gap true) +
      ∑ j, ∑ v, (g.externalGap p p.1 j v - g.externalGap p p.2.2.1 j v) := by
  have h : (𝔼 t, g.signed p t) =
      𝔼 t, 𝔼 u, ∑ n ∈ range g.slots, (g.keyChange p t u n + g.cipherChange p t u n) := by
    simp only [← g.signed_eq,Fintype.expect_const]
  rw [h]
  simp only [slots,by_cells,expect_sum_comm,expect_add_distrib,sum_add_distrib,
    g.mean_cipher,g.mean_key]

def linearPrivate : ℝ :=
  𝔼 p, g.atFixed p (fun s => ∑ j, ∑ v, ∑ i, s.across j v i)

theorem separate_key (p : g.Fixed) :
    g.atFixed p (fun s => s.gap true) = g.atFixed p (fun s => s.gap false) +
      g.atFixed p (fun s => ∑ j, ∑ v, ∑ i, s.across j v i) := by
  simp only [atFixed, ← Scene.gap_sub, expect_sub_distrib, add_sub_cancel]

end Run

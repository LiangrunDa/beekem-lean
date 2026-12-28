import Scratch.BeeKEMPPT.Research.matrix.JointClip
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Pi

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint
open Finset
open scoped BigOperators

variable {W H I : Type} [Fintype W] [Nonempty W] [Fintype I] [Nonempty I]
    (f g : W → H → ℝ) (menu : I → H × ℝ) {k : ℕ} [NeZero k]

def empiricalMin (z : Fin k → W) :=
  sInf (Set.range fun h ↦ empirical z (raw f g h))

def risk := sInf (Set.range fun h ↦ 𝔼 w, raw f g h w)

def Fits (choose : (Fin k → W) → H) :=
  ∀ z h, empirical z (raw f g (choose z)) ≤ empirical z (raw f g h)

def discrepancy (z : Fin k → W) (v : H × ℝ) :=
  (𝔼 w, bounded f g v w) - empirical z (bounded f g v)

def penalty (z : Fin k → W) :=
  univ.sup' univ_nonempty fun i ↦ discrepancy f g z (menu i)

def Controls : Prop :=
  ∀ {n : ℕ} [NeZero n] (z : Fin n → W) (v : H × ℝ),
    ∃ i, discrepancy f g z v ≤ discrepancy f g z (menu i)

theorem unbiased (k : ℕ) [NeZero k] (a : W → ℝ) :
    (𝔼 z : Fin k → W, empirical z a) = 𝔼 w, a w := by
  unfold empirical
  rw [expect_comm]
  refine Eq.trans ?_ (Fintype.expect_const (ι := Fin k) _)
  refine expect_congr rfl fun i _ ↦ ?_
  refine (Fintype.expect_equiv (Equiv.funSplitAt i W) _ (fun x ↦ a x.1) (fun _ ↦ rfl)).trans ?_
  rw [← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

omit [Fintype W] [Nonempty W] in
theorem empirical_bound (cross : Cross f g) (z : Fin k → W) (h : H) :
    empiricalMin f g z ≤ empirical z (raw f g h) := by
  refine csInf_le ⟨-1,?_⟩ (Set.mem_range_self h)
  rintro _ ⟨y,rfl⟩
  exact le_expect univ_nonempty fun i _ ↦ cross (z i) (z i) y

theorem optimal_bound [Nonempty H] (cross : Cross f g) :
    (𝔼 z : Fin k → W, empiricalMin f g z) ≤ risk f g := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨h,rfl⟩
  refine le_trans ?_ (unbiased k (raw f g h)).le
  exact expect_le_expect fun z _ ↦ empirical_bound f g cross z h

variable (choose : (Fin k → W) → H)

omit [Fintype W] [Nonempty W] in
theorem fitted_bound [Nonempty H] (cross : Cross f g)
    (best : Fits f g choose) (z : Fin k → W) :
    empirical z (bounded f g (shifted f z (choose z))) ≤ empiricalMin f g z := by
  refine (train_bound f g cross z (choose z)).trans (le_csInf (Set.range_nonempty _) ?_)
  rintro _ ⟨h,rfl⟩
  exact best z h

omit [Nonempty W] in
theorem validation_bound [Nonempty H] (cross : Cross f g) (best : Fits f g choose)
    (all : Controls f g menu) (z : Fin k → W) :
    (𝔼 w, bounded f g (shifted f z (choose z)) w) ≤ empiricalMin f g z + penalty f g menu z := by
  let v := shifted f z (choose z)
  obtain ⟨i,hi⟩ := all z v
  have diff : discrepancy f g z v ≤ penalty f g menu z :=
    hi.trans (le_sup' (fun j ↦ discrepancy f g z (menu j)) (mem_univ i))
  exact (sub_le_iff_le_add'.mp diff).trans (add_le_add (fitted_bound f g choose cross best z) le_rfl)

theorem conditional_bound [Nonempty H] (cross : Cross f g) (best : Fits f g choose)
    (all : Controls f g menu) :
    (𝔼 z : Fin k → W, 𝔼 w, bounded f g (shifted f z (choose z)) w) ≤
      risk f g + 𝔼 z : Fin k → W, penalty f g menu z := by
  refine (expect_le_expect (s := univ) (fun z _ ↦ validation_bound f g menu choose cross best all z)).trans ?_
  rw [expect_add_distrib]
  exact add_le_add (optimal_bound f g cross) le_rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint

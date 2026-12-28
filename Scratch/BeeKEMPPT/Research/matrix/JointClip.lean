import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint
open Finset
open scoped BigOperators

def clip (x : ℝ) := max (-1/2) (min (3/2) x)

theorem clip_bounds (x : ℝ) : clip x ∈ Set.Icc (-1/2) (3/2) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_upper {x : ℝ} (h : -1/2 ≤ x) : clip x ≤ x :=
  max_le h (min_le_right _ _)

theorem clip_lower {x : ℝ} (h : x ≤ 3/2) : x ≤ clip x :=
  le_max_of_le_right <| le_min h le_rfl

theorem clip_top {x : ℝ} (h : 3/2 ≤ x) : 3/2 ≤ clip x :=
  le_max_of_le_right <| le_min le_rfl h

theorem validate {x y q : ℝ} (bound : q ≤ 1) (shared : q ≤ x+y) (a : ℝ) :
    q ≤ clip (x-a) + clip (y+a) := by
  rcases le_total (3/2) (x-a) with large | small
  · linarith [clip_top large, (clip_bounds (y+a)).1]
  rcases le_total (3/2) (y+a) with top | low
  · linarith [clip_top top, (clip_bounds (x-a)).1]
  linarith [clip_lower small, clip_lower low]

theorem shared_bound {X H : Type} (d : H → X → ℝ) {K L : Set (ℝ × X)} {q : ℝ}
    (f g : H → ℝ) (left : ∀ h a x, (a,x) ∈ K → a - d h x ≤ f h)
    (right : ∀ h b x, (b,x) ∈ L → b + d h x ≤ g h)
    (joint : ∃ a b x, (a,x) ∈ K ∧ (b,x) ∈ L ∧ q ≤ a+b) (h : H) : q ≤ f h + g h := by
  obtain ⟨a,b,x,hk,hl,hq⟩ := joint
  linarith [left h a x hk,right h b x hl]

variable {W H : Type} {k : ℕ} [NeZero k] (f g : W → H → ℝ)

def raw (h : H) (w : W) := f w h + g w h

def bounded (v : H × ℝ) (w : W) := clip (f w v.1 - v.2) + clip (g w v.1 + v.2)

def shifted (z : Fin k → W) (h : H) : H × ℝ :=
  (h, univ.inf' univ_nonempty (fun i ↦ f (z i) h) + 1/2)

def empirical (z : Fin k → W) (score : W → ℝ) : ℝ := 𝔼 i, score (z i)

def Cross : Prop := ∀ w w' h, -1 ≤ f w h + g w' h

theorem shifted_ranges (cross : Cross f g) (z : Fin k → W) (h : H) (i : Fin k) :
    -1/2 ≤ f (z i) h - (shifted f z h).2 ∧ -1/2 ≤ g (z i) h + (shifted f z h).2 := by
  let u := fun j ↦ f (z j) h
  have le := inf'_le u (mem_univ i)
  obtain ⟨j,_,eq⟩ := exists_mem_eq_inf' univ_nonempty u
  change -1/2 ≤ u i - (univ.inf' univ_nonempty u + 1/2) ∧
    -1/2 ≤ g (z i) h + (univ.inf' univ_nonempty u + 1/2)
  have other : -1 ≤ u j + g (z i) h := cross (z j) (z i) h
  constructor <;> linarith

theorem train_bound (cross : Cross f g) (z : Fin k → W) (h : H) :
    empirical z (bounded f g (shifted f z h)) ≤ empirical z (raw f g h) := by
  refine expect_le_expect fun i _ ↦ ?_
  obtain ⟨left,right⟩ := shifted_ranges f g cross z h i
  change clip (f (z i) h - (shifted f z h).2) + clip (g (z i) h + (shifted f z h).2) ≤
    f (z i) h + g (z i) h
  linarith [clip_upper left,clip_upper right]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint

module

public import Proofs.BeeKEM.Security.SelectLevelsSlow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

def oriented (b : Bool) (x : ℝ) := if b then x else -x

def Bracket (q : Nat → Nat) (t : Nat → Amount) : Prop :=
  ∀ (b : Bool) (a : Nat), ∃ B l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ r ≤ B, (z : ℝ≥0∞)^a * ENNReal.ofReal (oriented b (t r z k)) ≤ 1

def PersistentSign (q : Nat → Nat) (t : Nat → Amount) : Prop :=
  ∃ (b : Bool) (a : Nat), ∀ B l : Nat, ∃ z ≥ l, ∃ k, 1 ≤ k ∧ k ≤ q z+2 ∧
    ∀ r ≤ B, 1 < (z : ℝ≥0∞)^a * ENNReal.ofReal (oriented b (t r z k))

theorem not_bracket {t : Nat → Amount} : ¬ Bracket q t ↔ PersistentSign q t := by
  unfold Bracket PersistentSign
  push Not
  rfl

namespace TailClose

variable {p : Amount} {t : Nat → Amount} (ok : TailClose q p t)

theorem orient_le (b : Bool) (x y : ℝ) :
    ENNReal.ofReal (oriented b x) ≤ ENNReal.ofReal (oriented b y) + ENNReal.ofReal |x-y| := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  cases b
  · exact (show -x = -y + -(x-y) by ring).le.trans
      (add_le_add le_rfl (neg_le_abs _))
  exact (show x = y + (x-y) by ring).le.trans (add_le_add le_rfl (le_abs_self _))

include ok

theorem side (test : Bracket q t) (b : Bool) :
    UniformSmall fun z k ↦ ENNReal.ofReal (oriented b (p z k)) := by
  apply UniformSmall.iff_accuracy.mpr
  intro a
  obtain ⟨B,l,find⟩ := test b (a+1)
  obtain ⟨u,low⟩ := ((ok.finite (B+1)).accuracy (a+1)).half
  refine ⟨max 2 (max l u),fun z hz k pos ↦ ?_⟩
  obtain ⟨two,rest⟩ := max_le_iff.mp hz
  obtain ⟨start,late⟩ := max_le_iff.mp rest
  obtain ⟨r,hr,small⟩ := find z start _ (clipped_pos q z pos) (clipped_le q z k)
  let x := t r z (clipped q z k)
  have half : (z : ℝ≥0∞)^a * ENNReal.ofReal (oriented b x) ≤ 1/2 := by
    apply (ENNReal.le_div_iff_mul_le (.inr one_ne_zero) (.inl ENNReal.ofNat_ne_top)).mpr
    refine (mul_le_mul_right (show (2 : ℝ≥0∞) ≤ z by exact_mod_cast two) _).trans ?_
    rw [mul_right_comm,← pow_succ]
    exact small
  have err : (z : ℝ≥0∞)^a * ENNReal.ofReal |p z k-x| ≤ 1/2 :=
    (mul_le_mul_right (Finset.single_le_sum (f := fun i ↦ error q p t i z k)
      (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))) _).trans (low z late k pos)
  refine (mul_le_mul_right (orient_le b (p z k) x) _).trans ?_
  rw [mul_add]
  exact (add_le_add half err).trans_eq (ENNReal.add_halves _)

theorem bracket_iff : UniformSmall (magnitude p) ↔ Bracket q t := by
  constructor
  · intro small b a
    obtain ⟨l,low⟩ := ((ok 0).iff_small.mp small).accuracy a
    refine ⟨0,l,fun z hz k pos le ↦ ⟨0,le_rfl,?_⟩⟩
    have cap : clipped q z k = k := min_eq_left le
    have h := low z hz k pos
    simp only [magnitude,cap] at h
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _).trans h
    cases b
    · exact neg_le_abs _
    exact le_abs_self _
  intro test
  refine ((ok.side test true).add (ok.side test false)).mono fun z k _ ↦ ?_
  rcases le_total 0 (p z k) with pos|neg
  · rw [magnitude,abs_of_nonneg pos]
    exact le_self_add
  rw [magnitude,abs_of_nonpos neg]
  exact le_add_self

theorem sign_iff : ¬ UniformSmall (magnitude p) ↔ PersistentSign q t :=
  (not_congr ok.bracket_iff).trans not_bracket

end TailClose

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

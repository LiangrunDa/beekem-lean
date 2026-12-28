import Scratch.BeeKEMPPT.SingleRetry
import Scratch.BeeKEMPPT.WeightedContact

/-!
At a terminal edge the law of a single attempt has two marks, pass with reward
and pass with complementary reward. No other attempt at this level needs to be
replayed by the external test. Old-state dependence stays inside the outer mean.
-/

noncomputable section
namespace BeeKEM.Retry.OneAttempt

open Finset WeightedContact
open scoped BigOperators

variable {A B I Ω X Y : Type} [Fintype A]

def mark (u : A → Option X) (f : X → ℝ) (b : Bool) : ℝ :=
  step u (fun x ↦ if b then f x else 1 - f x) 0

theorem two_marks (u : A → Option X) (f : X → ℝ) :
    mass u = mark u f true + mark u f false := by
  unfold mass mark step
  rw [← expect_add_distrib]
  refine expect_congr rfl fun a _ ↦ ?_
  cases u a <;> simp

variable [Nonempty A]

theorem two_marks_affine (u : A → Option X) (v : A → Option Y)
    (f : X → ℝ) (g : Y → ℝ) (c : ℝ) :
    step u f c - step v g c =
      (1-c) * (mark u f true - mark v g true) -
        c * (mark u f false - mark v g false) := by
  rw [step_eq, step_eq v, two_marks u f, two_marks v g]
  change mark u f true + _ - (mark v g true + _) = _
  ring

def dist (u : A → Option X) (v : A → Option Y) (f : X → ℝ) (g : Y → ℝ) :=
  max |mark u f true - mark v g true| |mark u f false - mark v g false|

theorem affine_bound (u : A → Option X) (v : A → Option Y)
    (f : X → ℝ) (g : Y → ℝ) (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) :
    |step u f c - step v g c| ≤ dist u v f g := by
  rw [two_marks_affine]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hc.2), abs_of_nonneg hc.1]
  calc
    _ ≤ (1-c) * dist u v f g + c * dist u v f g :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hc.2))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hc.1)
    _ = _ := by ring

/-- The continuation may use all the information from the prefix. -/
theorem bound (u : A → Option X) (v : A → Option Y)
    (f : X → ℝ) (g : Y → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (n : ℕ) :
    |first u f n - first v g n| ≤ n * dist u v f g := by
  have p : 0 ≤ mass u := expect_nonneg fun a _ ↦ by cases u a <;> simp
  have q : mass u ≤ 1 := expect_le univ_nonempty fun a _ ↦ by cases u a <;> simp
  induction n with
  | zero => simp [first]
  | succ n ih =>
    rw [first, first]
    refine (abs_sub_le _ (step u f (first v g n)) _).trans ?_
    have h : |step u f (first u f n) - step u f (first v g n)| ≤
        n * dist u v f g := by
      rw [step_eq, step_eq u f (first v g n), add_sub_add_left_eq_sub, ← mul_sub,
        abs_mul, abs_of_nonneg (sub_nonneg.mpr q)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ p)).trans ih
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add h (affine_bound u v f g _ (first_bounds v g hg n))

variable {R : Type} [Fintype R]

/-- Absolute value taken after the fresh focus and its continuation were averaged.
    The pre-attempt reach factor may be arbitrary, even unavailable to the test. -/
theorem average (u : R → A → Option X) (v : R → A → Option Y)
    (f : R → X → ℝ) (g : R → Y → ℝ) (hg : ∀ r y, 0 ≤ g r y ∧ g r y ≤ 1)
    (w : R → ℝ) (hw : ∀ r, |w r| ≤ 1) (n : ℕ) :
    |𝔼 r, w r * (first (u r) (f r) n - first (v r) (g r) n)| ≤
      n * ∑ b : Bool, 𝔼 r, |mark (u r) (f r) b - mark (v r) (g r) b| := by
  rw [← expect_sum_comm, mul_expect]
  refine (abs_expect_le _ _).trans <| expect_le_expect fun r _ ↦ ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hw r)).trans
    ((bound (u r) (v r) _ _ (hg r) n).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  rw [Fintype.sum_bool]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _))

variable [Nonempty R] [Fintype Ω] [Nonempty Ω] [Fintype B] [Nonempty B] [Fintype I]

def norm (d : Ω → B → R → ℝ) (t : Ω → B → ℝ) :=
  𝔼 o, 𝔼 r, |𝔼 b, t o b * d o b r|

def boxes (d : Ω → B → R → ℝ) :=
  𝔼 o, 𝔼 b, 𝔼 c, 𝔼 r, 𝔼 s, (d o b r * d o c r) * (d o b s * d o c s)

theorem norm_pow (d : Ω → B → R → ℝ) (t : Ω → B → ℝ)
    (ht : ∀ o b, |t o b| ≤ 1) : norm d t ^ 4 ≤ boxes d :=
  weighted d t ht

omit [Nonempty R] [Nonempty Ω] [Nonempty B] in
theorem replay (h : R → ℝ) (d : I → Ω → B → R → ℝ)
    (s : I → Ω → R → ℝ) (t : I → Ω → B → ℝ) (hs : ∀ i o r, |s i o r| ≤ 1)
    (eq : ∀ r, h r = ∑ i, 𝔼 o, s i o r * (𝔼 b, t i o b * d i o b r)) :
    (𝔼 r, |h r|) ≤ ∑ i, norm (d i) (t i) := by
  simp_rw [eq]
  refine (expect_le_expect (s := univ) fun r _ ↦ abs_sum_le_sum_abs _ univ).trans ?_
  rw [expect_sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  unfold norm
  rw [expect_comm (s := (univ : Finset Ω))]
  refine expect_le_expect fun r _ ↦ (abs_expect_le _ _).trans <|
    expect_le_expect fun o _ ↦ ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hs i o r)

/-- A single bounded family of two marked responses is enough for any number
    of same-level retries. The public tests only enter through d. -/
theorem strip (u : R → A → Option X) (v : R → A → Option Y)
    (f : R → X → ℝ) (g : R → Y → ℝ) (hg : ∀ r y, 0 ≤ g r y ∧ g r y ≤ 1)
    (w : R → ℝ) (hw : ∀ r, |w r| ≤ 1) (n : ℕ)
    (d : Bool → I → Ω → B → R → ℝ)
    (s : Bool → I → Ω → R → ℝ) (t : Bool → I → Ω → B → ℝ)
    (hs : ∀ k i o r, |s k i o r| ≤ 1) (ht : ∀ k i o b, |t k i o b| ≤ 1)
    (eq : ∀ k r, mark (u r) (f r) k - mark (v r) (g r) k =
      ∑ i, 𝔼 o, s k i o r * (𝔼 b, t k i o b * d k i o b r)) :
    ∃ e : Bool → I → ℝ, (∀ k i, 0 ≤ e k i ∧ e k i ^ 4 ≤ boxes (d k i)) ∧
      |𝔼 r, w r * (first (u r) (f r) n - first (v r) (g r) n)| ≤
        n * ∑ k, ∑ i, e k i := by
  refine ⟨fun k i ↦ norm (d k i) (t k i), fun k i ↦ ⟨?_, norm_pow _ _ (ht k i)⟩, ?_⟩
  · exact expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ abs_nonneg _
  refine (average u v f g hg w hw n).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine sum_le_sum fun k _ ↦ ?_
  exact replay _ (d k) (s k) (t k) (hs k) (eq k)

end BeeKEM.Retry.OneAttempt

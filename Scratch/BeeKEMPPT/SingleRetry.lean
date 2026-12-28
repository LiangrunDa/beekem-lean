import Scratch.BeeKEMPPT.GeometricWeight

noncomputable section
namespace BeeKEM.Retry

open Selection Finset
open scoped BigOperators

variable {A B X : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

def step (u : A → Option X) (f : X → ℝ) (c : ℝ) := 𝔼 a, (u a).elim c f

def mass (u : A → Option X) := step u (fun _ => 1) 0

def first (u : A → Option X) (f : X → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => step u f (first u f n)

theorem step_eq (u : A → Option X) (f : X → ℝ) (c : ℝ) :
    step u f c = step u f 0 + (1-mass u)*c := by
  have h : (1 : ℝ) = 𝔼 _a : A, (1:ℝ) := (Fintype.expect_const _).symm
  unfold mass step
  rw [h, ← expect_sub_distrib, expect_mul, ← expect_add_distrib]
  refine expect_congr rfl fun a _ => ?_
  cases u a <;> simp

theorem first_bounds (u : A → Option X) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (n : ℕ) :
    0 ≤ first u f n ∧ first u f n ≤ 1 := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    rw [first, step]
    constructor
    · refine expect_nonneg fun a _ => ?_
      cases u a
      · exact ih.1
      · exact (hf _).1
    · refine expect_le univ_nonempty fun a _ => ?_
      cases u a
      · exact ih.2
      · exact (hf _).2

theorem entry_eq (u : A → Option X) (f : X → ℝ) (n : ℕ) :
    step u f 0 - mass u * first u f n = (1-mass u)^n * step u f 0 := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    rw [first, step_eq u f (first u f n),pow_succ]
    linear_combination (1-mass u) * ih

theorem entry_error (u : A → Option X) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (n : ℕ) :
    0 ≤ step u f 0 - mass u * first u f n ∧
    step u f 0 - mass u * first u f n ≤ 1 / ((n:ℝ)+1) := by
  have p : mass u ≤ 1 := expect_le univ_nonempty fun a _ => by cases u a <;> simp
  have x : 0 ≤ step u f 0 := expect_nonneg fun a _ => by
    cases u a <;> simp [hf]
  have y : step u f 0 ≤ mass u := expect_le_expect fun a _ => by
    cases u a <;> simp [hf]
  rw [entry_eq, mul_comm]
  exact ⟨mul_nonneg x (pow_nonneg (sub_nonneg.mpr p) n),
    (mul_le_mul_of_nonneg_right y (pow_nonneg (sub_nonneg.mpr p) n)).trans
      (tail_estimate _ p n)⟩

theorem replace_one (u v : A → Option X) (f g : X → ℝ) (n : ℕ) :
    first u f n - first v g n =
      ∑ i ∈ range n, (1-mass u)^i *
        (step u f (first v g (n-1-i)) - step v g (first v g (n-1-i))) := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    rw [sum_range_succ', first, first]
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    have sub (i : ℕ) : n-(i+1)=n-1-i := by omega
    conv_rhs =>
      lhs
      arg 2
      ext i
      rw [sub, pow_succ', mul_assoc]
    rw [← mul_sum, ← ih, step_eq u f (first u f n), step_eq u f (first v g n)]
    ring

theorem same_gate (u : A → Option X) (f g : X → ℝ) (n : ℕ) :
    first u f n - first u g n =
      ∑ i ∈ range n, (1-mass u)^i * step u (fun x => f x - g x) 0 := by
  rw [replace_one]
  refine sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  rw [step, step, step, ← expect_sub_distrib]
  refine expect_congr rfl fun a _ => ?_
  cases u a <;> simp

variable {Y : Type}

theorem terminal (outer : A → Option X) (u v : X → B → Option Y)
    (f g : X → Y → ℝ) (n : ℕ) :
    first outer (fun x => first (u x) (f x) n) n -
      first outer (fun x => first (v x) (g x) n) n =
    ∑ i ∈ range n, ∑ j ∈ range n, (1-mass outer)^i *
      step outer (fun x =>
        (1-mass (u x))^j *
        (step (u x) (f x) (first (v x) (g x) (n-1-j)) -
         step (v x) (g x) (first (v x) (g x) (n-1-j)))) 0 := by
  rw [same_gate]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  refine congrArg (_ * ·) ?_
  unfold step
  rw [← expect_sum_comm]
  refine expect_congr rfl fun a _ => ?_
  cases outer a with
  | none => simp
  | some x => exact replace_one (u x) (v x) (f x) (g x) n

section Routes

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev Tape (I : Type) := I → Bool

def next (sel : Tape I → Option J) (old : J → Tape I → Option J)
    (w : Tape I) : Option J :=
  (sel w).bind fun j => old j w

def resume (keep : J → I → Bool) (trial : J → Tape I → Option X)
    (score : J → X → ℝ) (n : ℕ) (j : J) (w : Tape I) : ℝ :=
  first (fun y => trial j (splice (keep j) w y)) (score j) n

omit [Fintype J] [DecidableEq J] in
theorem resume_saved (keep : J → I → Bool) (trial : J → Tape I → Option X)
    (score : J → X → ℝ) (n : ℕ) (j : J) (w y : Tape I) :
    resume keep trial score n j (splice (keep j) w y) = resume keep trial score n j w := by
  simp only [resume, saved]

def total (sel : Tape I → Option J) (f : J → Tape I → ℝ) : ℝ :=
  𝔼 w, (sel w).elim 0 fun j => f j w

def forwarded (sel : Tape I → Option J) (F : J → Tape I → ℝ)
    (_ : J) (w : Tape I) := (sel w).elim 0 (fun j => F j w)

theorem transfer (keep : J → I → Bool) (sel : Tape I → Option J)
    (old : J → Tape I → Option J)
    (stable : ∀ j w y, old j (splice (keep j) w y) = old j w)
    (trial : J → Tape I → Option X) (score : J → X → ℝ) (n : ℕ) :
    (∑ j, 𝔼 w, hit keep sel j w *
      (old j w).elim 0 (fun _ => resume keep trial score n j w)) =
    total (next sel old) (forwarded sel (resume keep trial score n)) := by
  rw [aggregate keep sel (fun j w => (old j w).elim 0
      (fun _ => resume keep trial score n j w))
      (fun j w y => by rw [stable j w y, resume_saved])]
  refine expect_congr rfl fun w _ => ?_
  unfold next forwarded
  cases sel w with
  | none => rfl
  | some j =>
    simp only [Option.elim_some,Option.bind_some]

end Routes

#print axioms step_eq
#print axioms first_bounds
#print axioms entry_eq
#print axioms entry_error
#print axioms replace_one
#print axioms same_gate
#print axioms terminal
#print axioms resume_saved
#print axioms transfer

end BeeKEM.Retry
end

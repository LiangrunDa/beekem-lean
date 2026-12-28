import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.Particle

open Finset Real

noncomputable section

structure Law (X : Type) where
  E : (X → ℝ) → ℝ
  add (f g : X → ℝ) : E (fun x ↦ f x + g x) = E f + E g
  scale (c : ℝ) (f : X → ℝ) : E (fun x ↦ c * f x) = c * E f
  mono {f g : X → ℝ} (le : ∀ x, f x ≤ g x) : E f ≤ E g
  const (c : ℝ) : E (fun _ ↦ c) = c

variable {X Y : Type}

namespace Law

def pure (x : X) : Law X where
  E f := f x
  add _ _ := rfl
  scale _ _ := rfl
  mono le := le x
  const _ := rfl

def bind (u : Law X) (k : X → Law Y) : Law Y where
  E f := u.E fun x ↦ (k x).E f
  add f g := by simp only [add]
  scale c f := by simp only [scale]
  mono le := u.mono fun x ↦ (k x).mono le
  const c := by simp only [const]

def map (u : Law X) (f : X → Y) : Law Y := u.bind fun x ↦ pure (f x)

def iid (u : Law X) : (n : ℕ) → Law (Fin n → X)
  | 0 => pure Fin.elim0
  | n+1 => u.bind fun x ↦ (iid u n).map (fun y ↦ Fin.cons x y)

theorem iid_succ (u : Law X) (n : ℕ) (f : (Fin (n+1) → X) → ℝ) :
    (u.iid (n+1)).E f =
      u.E fun x ↦ (u.iid n).E fun y ↦ f (Fin.cons x y) := by
  rw [iid]
  rfl

theorem sub (u : Law X) (f g : X → ℝ) :
    u.E (fun x ↦ f x - g x) = u.E f - u.E g := by
  have h := u.scale (-1) g
  simp only [neg_one_mul] at h
  simp only [sub_eq_add_neg, add, h]

theorem pos (u : Law X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ u.E f :=
  (u.const 0).symm.le.trans (u.mono h)

theorem sum (u : Law X) {I : Type} (s : Finset I) (f : I → X → ℝ) :
    u.E (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, u.E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [const]
  | @insert a s h ih => simp only [sum_insert h, add, ih]

theorem first (u : Law X) (f : X → ℝ) (n : ℕ) :
    (u.iid n).E (fun x ↦ ∑ i, f (x i)) = n * u.E f := by
  induction n with
  | zero => simp [const]
  | succ n ih =>
    rw [iid_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add, const, ih]
    push_cast
    ring

theorem expand (u : Law X) (c : ℝ) (f : X → ℝ) :
    u.E (fun x ↦ (c + f x)^2) =
      c^2 + 2*c*u.E f + u.E (fun x ↦ f x^2) := by
  have h : ∀ x, (c + f x)^2 = c^2 + 2*c*f x + f x^2 := fun x ↦ by ring
  simp only [h, add, scale, const]

theorem second (u : Law X) (f : X → ℝ) (n : ℕ) :
    (u.iid n).E (fun x ↦ (∑ i, f (x i))^2) =
      (n * u.E f)^2 + n * (u.E (fun x ↦ f x^2) - (u.E f)^2) := by
  induction n with
  | zero => simp [const]
  | succ n ih =>
    rw [iid_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, expand, first, ih]
    have h : ∀ x, 2*f x*(n * u.E f) = (2 * (n * u.E f)) * f x := fun x ↦ by ring
    simp only [h, add, scale, const]
    push_cast
    ring

end Law

variable {n : ℕ}

structure Pool (n : ℕ) (X : Type) where
  z : ℝ
  points : Fin (n+1) → X

structure Stage (X : Type) where
  gain : X → ℝ
  positive : ∀ x, 0 < gain x
  move : X → Law X

def Pool.value (x : Pool n X) (h : X → ℝ) : ℝ :=
  x.z / (n + 1 : ℝ) * ∑ i, h (x.points i)

def Stage.back (g : Stage X) (h : X → ℝ) (x : X) : ℝ :=
  g.gain x * (g.move x).E h

def Stage.total (g : Stage X) (x : Pool n X) : ℝ := ∑ i, g.gain (x.points i)

theorem total_pos (g : Stage X) (x : Pool n X) : 0 < g.total x :=
  Finset.sum_pos (fun _ _ ↦ g.positive _) univ_nonempty

def choose (g : Stage X) (x : Pool n X) : Law X where
  E h := (g.total x)⁻¹ * ∑ i, g.back h (x.points i)
  add f h := by simp only [Stage.back, Law.add, mul_add, sum_add_distrib]
  scale c f := by
    simp only [Stage.back, Law.scale]
    simp only [mul_left_comm _ c, ← mul_sum]
  mono le := mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
      (Law.mono _ le) (g.positive _).le) (inv_pos.mpr (total_pos _ _)).le
  const c := by
    simp only [Stage.back, Law.const, ← sum_mul]
    change (g.total x)⁻¹ * (g.total x * c) = c
    exact inv_mul_cancel_left₀ (total_pos _ _).ne' _

def sample (n : ℕ) (u : Law X) (z : ℝ) : Law (Pool n X) :=
  (u.iid (n+1)).map fun y ↦ ⟨z, y⟩

def step (g : Stage X) (x : Pool n X) : Law (Pool n X) :=
  sample n (choose g x) (x.value g.gain)

theorem sample_first (n : ℕ) (u : Law X) (z : ℝ) (h : X → ℝ) :
    (sample n u z).E (fun y ↦ y.value h) = z * u.E h := by
  change (u.iid (n+1)).E (fun x ↦ z / (n+1 : ℝ) * ∑ i, h (x i)) = _
  rw [Law.scale, Law.first]
  push_cast
  field_simp

theorem sample_second (n : ℕ) (u : Law X) (z : ℝ) (h : X → ℝ) :
    (sample n u z).E (fun y ↦ (y.value h)^2) = (z * u.E h)^2 +
      z^2 / (n+1 : ℝ) * (u.E (fun r ↦ h r^2) - (u.E h)^2) := by
  change (u.iid (n+1)).E (fun x ↦ (z / (n+1 : ℝ) * ∑ i, h (x i))^2) = _
  simp only [mul_pow, Law.scale, Law.second]
  push_cast
  field_simp

theorem normal (g : Stage X) (x : Pool n X) (h : X → ℝ) :
    x.value g.gain * (choose g x).E h = x.value (g.back h) := by
  change x.z / (n+1 : ℝ) * g.total x *
    ((g.total x)⁻¹ * ∑ i, g.back h (x.points i)) = _
  rw [mul_assoc, mul_inv_cancel_left₀ (total_pos _ _).ne']
  rfl

theorem step_first (g : Stage X) (x : Pool n X) (h : X → ℝ) :
    (step g x).E (fun y ↦ y.value h) = x.value (g.back h) := by
  rw [step, sample_first, normal]

theorem step_second (g : Stage X) (x : Pool n X) (h : X → ℝ) :
    (step g x).E (fun y ↦ (y.value h)^2) = (x.value (g.back h))^2 +
      (x.value g.gain)^2 / (n+1 : ℝ) *
      ((choose g x).E (fun r ↦ h r^2) - ((choose g x).E h)^2) := by
  rw [step, sample_second, normal]

def variance (u : Law X) (h : X → ℝ) : ℝ :=
  u.E (fun r ↦ h r^2) - (u.E h)^2

theorem variance_pos (u : Law X) (h : X → ℝ) : 0 ≤ variance u h := by
  have p := u.pos (fun r ↦ sq_nonneg (-(u.E h) + h r))
  rw [Law.expand] at p
  unfold variance
  linarith

def future : List (Stage X) → (X → ℝ)
  | [] => fun _ ↦ 1
  | g :: t => g.back (future t)

def run : List (Stage X) → Pool n X → Law (Pool n X)
  | [], x => Law.pure x
  | g :: t, x => (step g x).bind (run t)

def cost : List (Stage X) → Pool n X → ℝ
  | [], _ => 0
  | g :: t, x => (x.value g.gain)^2 * variance (choose g x) (future t) +
    (step g x).E (cost t)

theorem cost_pos (t : List (Stage X)) (x : Pool n X) : 0 ≤ cost t x := by
  induction t generalizing x with
  | nil => exact le_rfl
  | cons g t ih =>
    exact add_nonneg (mul_nonneg (sq_nonneg _) (variance_pos _ _)) (Law.pos _ ih)

theorem single (x : Pool n X) : x.value (fun _ ↦ 1) = x.z := by
  simp [Pool.value]
  field_simp

theorem run_first (t : List (Stage X)) (x : Pool n X) :
    (run t x).E Pool.z = x.value (future t) := by
  induction t generalizing x with
  | nil => exact (single _).symm
  | cons g t ih =>
    change (step g x).E (fun y ↦ (run t y).E Pool.z) = x.value (g.back (future t))
    simp only [ih, step_first]

theorem run_second (t : List (Stage X)) (x : Pool n X) :
    (run t x).E (fun y ↦ y.z^2) =
      (x.value (future t))^2 + (n+1 : ℝ)⁻¹ * cost t x := by
  induction t generalizing x with
  | nil =>
    change x.z^2 = (x.value (fun _ ↦ 1))^2 + _ * 0
    rw [single, mul_zero, add_zero]
  | cons g t ih =>
    change (step g x).E (fun y ↦ (run t y).E (fun a ↦ a.z^2)) = _
    simp only [ih, Law.add, Law.scale, step_second, cost, future, variance]
    ring

def estimate (n : ℕ) (u : Law X) (t : List (Stage X)) : Law (Pool n X) :=
  (sample n u 1).bind (run t)

def charge (n : ℕ) (u : Law X) (t : List (Stage X)) : ℝ :=
  variance u (future t) + (sample n u 1).E (cost t)

theorem estimate_first (n : ℕ) (u : Law X) (t : List (Stage X)) :
    (estimate n u t).E Pool.z = u.E (future t) := by
  change (sample n u 1).E (fun x ↦ (run t x).E Pool.z) = _
  simp only [run_first, sample_first, one_mul]

theorem estimate_second (n : ℕ) (u : Law X) (t : List (Stage X)) :
    (estimate n u t).E (fun x ↦ x.z^2) =
      (u.E (future t))^2 + (n+1 : ℝ)⁻¹ * charge n u t := by
  change (sample n u 1).E (fun x ↦ (run t x).E (fun a ↦ a.z^2)) = _
  simp only [run_second, Law.add, Law.scale, sample_second, charge, variance]
  ring

def hit (x a : ℝ) : ℝ := if a ≤ x then 1 else 0

theorem hit_pos (x a : ℝ) : 0 ≤ hit x a := by
  unfold hit
  split <;> norm_num

theorem hit_le (x a : ℝ) : hit x a ≤ 1 := by
  unfold hit
  split <;> norm_num

theorem hit_point {x a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    4*c*x ≤ 4*c*a + x^2 + 4*c^2 * hit x a := by
  unfold hit
  split
  · nlinarith [sq_nonneg (x - 2*c)]
  · nlinarith [sq_nonneg x]

theorem hit_prob (u : Law X) (h : X → ℝ) {a B : ℝ}
    (ha : 0 < a) (hB : 0 < B) (big : 2*a ≤ u.E h)
    (cheap : u.E (fun x ↦ h x^2) ≤ B * (u.E h)^2) :
    1 ≤ 4*B * u.E (fun x ↦ hit (h x) a) := by
  have m : 0 < u.E h := lt_of_lt_of_le (by positivity) big
  have le := u.mono fun x ↦ hit_point (x := h x) ha.le (mul_pos hB m)
  rw [Law.scale, Law.add, Law.add, Law.const, Law.scale] at le
  apply le_of_mul_le_mul_left _ (mul_pos hB (sq_pos_of_pos m))
  nlinarith only [le, cheap, mul_le_mul_of_nonneg_left big (mul_pos hB m).le]

theorem good (n : ℕ) (u : Law X) (t : List (Stage X)) {a B : ℝ}
    (ha : 0 < a) (hB : 0 < B) (big : 2*a ≤ u.E (future t))
    (cheap : charge n u t ≤ (n+1 : ℝ) * (B-1) * (u.E (future t))^2) :
    1 ≤ 4*B * (estimate n u t).E (fun x ↦ hit x.z a) := by
  apply hit_prob _ Pool.z ha hB
  · rwa [estimate_first]
  · rw [estimate_first, estimate_second]
    have c := mul_le_mul_of_nonneg_left cheap (by positivity : 0 ≤ (n+1 : ℝ)⁻¹)
    refine (add_le_add_right c ((u.E (future t))^2)).trans (le_of_eq ?_)
    field_simp
    ring

end

end BeeKEM.Particle

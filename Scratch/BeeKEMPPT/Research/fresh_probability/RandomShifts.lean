import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Abel
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace BeeKEM.Research.FreshProbability.RandomShifts

open Finset
open scoped BigOperators Pointwise

variable {X G : Type*}

def flag (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

@[simp] theorem flag_yes {p : Prop} (h : p) : flag p = 1 := by simp [flag, h]
@[simp] theorem flag_no {p : Prop} (h : ¬ p) : flag p = 0 := by simp [flag, h]

theorem flag_nonneg (p : Prop) : 0 ≤ flag p := by
  unfold flag
  split <;> norm_num

theorem flag_le (p : Prop) : flag p ≤ 1 := by
  unfold flag
  split <;> norm_num

theorem flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases hp : p <;> simp [hp]

def density [Fintype X] (A : Set X) : ℝ := 𝔼 x, flag (x ∈ A)

theorem density_nonneg [Fintype X] (A : Set X) : 0 ≤ density A :=
  expect_nonneg fun _ _ => flag_nonneg _

theorem density_le_one [Fintype X] [Nonempty X] (A : Set X) : density A ≤ 1 :=
  expect_le univ_nonempty fun _ _ => flag_le _

theorem density_mono [Fintype X] {A C : Set X} (h : A ⊆ C) : density A ≤ density C := by
  refine expect_le_expect fun x _ => ?_
  by_cases hx : x ∈ A
  · rw [flag_yes hx, flag_yes (h hx)]
  · rw [flag_no hx]
    exact flag_nonneg _

variable [AddCommGroup G]

def shift (B : Set G) (v : G) : Set G := {x | x-v ∈ B}

theorem shift_eq (B : Set G) (v : G) : shift B v = B + {v} := by
  ext x
  change x-v ∈ B ↔ ∃ y ∈ B, ∃ z ∈ ({v} : Set G), y+z=x
  constructor
  · intro h
    exact ⟨x-v,h,v,rfl,sub_add_cancel x v⟩
  · rintro ⟨y,hy,z,rfl,rfl⟩
    simpa using hy

def step (B : Set G) (v : G) : Set G := B ∩ shift B v

@[simp] theorem mem_step (B : Set G) (v x : G) :
    x ∈ step B v ↔ x ∈ B ∧ x-v ∈ B := Iff.rfl

def remain : {k : ℕ} → Set G → (Fin k → G) → Set G
  | 0, B, _ => B
  | k+1, B, u => remain (k := k) (step B (u 0)) (fun i => u i.succ)

def offset {k : ℕ} (u : Fin k → G) (s : Fin k → Bool) :=
  ∑ i, if s i then u i else 0

@[simp] theorem remain_cons (B : Set G) {k : ℕ} (v : G) (u : Fin k → G) :
    remain B (Fin.cons v u) = remain (step B v) u := by simp [remain]

theorem mem_remain (B : Set G) {k : ℕ} (u : Fin k → G) (x : G) :
    x ∈ remain B u ↔ ∀ s : Fin k → Bool, x - offset u s ∈ B := by
  induction k generalizing B with
  | zero => simp [remain, offset]
  | succ k ih =>
    let w := fun i : Fin k => u i.succ
    have split (s : Fin (k+1) → Bool) :
        offset u s = offset w (fun i => s i.succ) + if s 0 then u 0 else 0 := by
      rw [offset,Fin.sum_univ_succ,add_comm]
      rfl
    rw [remain, ih]
    change (∀ s, x - offset w s ∈ step B (u 0)) ↔ _
    constructor
    · intro h s
      rw [split, ← sub_sub]
      cases hs : s 0
      · simpa using ((mem_step _ _ _).mp (h (fun i => s i.succ))).1
      · exact ((mem_step _ _ _).mp (h (fun i => s i.succ))).2
    · intro h s
      have a := h (Fin.cons false s)
      have b := h (Fin.cons true s)
      rw [split] at a b
      exact (mem_step _ _ _).mpr ⟨by simpa using a, by simpa [sub_sub] using b⟩

theorem mem_remain_finset (B : Set G) {k : ℕ} (u : Fin k → G) (x : G) :
    x ∈ remain B u ↔ ∀ J : Finset (Fin k), x - (∑ j ∈ J, u j) ∈ B := by
  rw [mem_remain]
  constructor
  · intro h J
    have hu := h (fun i => decide (i ∈ J))
    simpa [offset,← sum_filter] using hu
  · intro h s
    simpa [offset,sum_filter] using h (univ.filter (fun i => s i = true))

theorem misses (S : Set G) {k : ℕ} (u : Fin k → G) (x : G) :
    x ∈ remain Sᶜ u ↔ ∀ J : Finset (Fin k), x ∉ S + {∑ j ∈ J, u j} := by
  simp only [mem_remain_finset, ← shift_eq, shift, Set.mem_ofPred_eq, Set.mem_compl_iff]

theorem card_masks (k : ℕ) : Fintype.card (Fin k → Bool) = 2^k := by simp

variable [Fintype G]

theorem mean_step (B : Set G) : (𝔼 v, density (step B v)) = density B ^ 2 := by
  unfold density
  rw [expect_comm, pow_two, expect_mul]
  refine expect_congr rfl fun x _ => ?_
  simp only [mem_step, flag_and, ← mul_expect]
  let e : G ≃ G := ⟨fun v => x-v, fun v => x-v,
    fun _ => sub_sub_cancel x _,fun _ => sub_sub_cancel x _⟩
  exact congrArg (flag (x ∈ B) * ·)
    (Fintype.expect_equiv e _ _ (fun _ => rfl))

theorem density_step_le (B : Set G) (v : G) : density (step B v) ≤ density B :=
  density_mono fun _ h => h.1

theorem markov_step (B : Set G) {t : ℝ} (ht : 0 < t) :
    density {v : G | t ≤ density (step B v)} ≤ density B ^ 2 / t := by
  rw [← mean_step B,expect_div]
  refine expect_le_expect fun v _ => ?_
  rw [Set.mem_ofPred_eq]
  by_cases h : t ≤ density (step B v)
  · rw [flag_yes h]
    exact (one_le_div ht).mpr h
  · rw [flag_no h]
    exact div_nonneg (density_nonneg _) ht.le

omit [AddCommGroup G] in

theorem mean_cons {k : ℕ} (f : (Fin (k+1) → G) → ℝ) :
    (𝔼 u, f u) = 𝔼 v, 𝔼 w : Fin k → G, f (Fin.cons v w) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => G)
  have h := (Fintype.expect_equiv e (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm
  rw [← univ_product_univ,expect_product] at h
  exact h

theorem conditional_step {Y : Type*} [Fintype Y] (B : Y → Set G) (w : Y → ℝ) :
    (𝔼 y, 𝔼 v, w y * density (step (B y) v)) = 𝔼 y, w y * density (B y)^2 := by
  simp only [← mul_expect, mean_step]

def tail (B : Set G) (k : ℕ) (t : ℝ) : ℝ :=
  density {u : Fin k → G | t ≤ density (remain B u)}

theorem tail_succ (B : Set G) (k : ℕ) (t : ℝ) :
    tail B (k+1) t = 𝔼 v, tail (step B v) k t := by
  unfold tail density
  rw [mean_cons]
  simp only [Set.mem_ofPred_eq,remain_cons]

theorem tail_one (B : Set G) (k : ℕ) (t : ℝ) : tail B k t ≤ 1 :=
  density_le_one _

theorem tail_pow (B : Set G) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    tail B k (b^(2^k : ℕ)) ≤ (density B / b)^2 ∧
    tail B k (b^(2^k : ℕ)) ≤ density B / b := by
  induction k generalizing B b with
  | zero =>
    simp only [pow_zero,pow_one]
    by_cases h : b ≤ density B
    · have r := (one_le_div hb).mpr h
      exact ⟨(tail_one _ _ _).trans (one_le_pow₀ r), (tail_one _ _ _).trans r⟩
    · have empty : tail B 0 b = 0 := by
        rw [tail,density]
        simp [remain,h]
      rw [empty]
      exact ⟨sq_nonneg _,div_nonneg (density_nonneg _) hb.le⟩
  | succ k ih =>
    have first : tail B (k+1) (b^(2^(k+1) : ℕ)) ≤ (density B / b)^2 := by
      rw [tail_succ, pow_succ' 2 k, pow_mul, div_pow, ← mean_step B, expect_div]
      exact expect_le_expect fun v _ => (ih (step B v) (pow_pos hb 2)).2
    refine ⟨first,?_⟩
    rcases le_total 1 (density B / b) with h | h
    · exact (tail_one _ _ _).trans h
    · rw [pow_two] at first
      exact first.trans (mul_le_of_le_one_right (div_nonneg (density_nonneg _) hb.le) h)

theorem tail_after (B : Set G) (k r : ℕ) {b : ℝ} (hb : 0 < b) :
    tail B (k+r) (b^(2^k : ℕ)) ≤ density B^(r+1) / b := by
  induction r generalizing B with
  | zero => simpa using (tail_pow B k hb).2
  | succ r ih =>
    rw [← Nat.add_assoc,tail_succ]
    refine (expect_le_expect (s := univ) (fun v _ => ih (step B v))).trans ?_
    have eq : density B^(r+1+1) = density B^r * (𝔼 v, density (step B v)) := by
      rw [mean_step, ← pow_add]
    rw [eq, mul_expect, expect_div]
    refine expect_le_expect fun v _ => div_le_div_of_nonneg_right ?_ hb.le
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (density_nonneg _) (density_step_le B v) r) (density_nonneg _)

theorem density_compl [Fintype X] [Nonempty X] (S : Set X) :
    density Sᶜ = 1 - density S := by
  rw [eq_sub_iff_add_eq, density, density, ← expect_add_distrib]
  have h (x : X) : flag (x ∈ Sᶜ) + flag (x ∈ S) = 1 := by
    by_cases hx : x ∈ S <;> simp [hx]
  simp only [h, Fintype.expect_const]

theorem one_le_card_mul [Fintype X] (S : Set X) (h : S.Nonempty) :
    1 ≤ (Fintype.card X : ℝ) * density S := by
  obtain ⟨x,hx⟩ := h
  rw [density,Fintype.card_mul_expect]
  exact (flag_yes hx).symm.le.trans
    (single_le_sum (f := fun y => flag (y ∈ S)) (fun _ _ => flag_nonneg _) (mem_univ x))

def Covers (S : Set G) {k : ℕ} (u : Fin k → G) : Prop :=
  ∀ x : G, ∃ J : Finset (Fin k), x + (∑ j ∈ J, u j) ∈ S

omit [Fintype G] in
theorem failure_iff (S : Set G) {k : ℕ} (u : Fin k → G) :
    ¬ Covers S u ↔ (remain Sᶜ u).Nonempty := by
  classical
  unfold Covers
  rw [not_forall]
  simp only [not_exists]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x + ∑ j, u j,(mem_remain_finset _ _ _).mpr fun J => ?_⟩
    have eq : x + (∑ j, u j) - (∑ j ∈ J, u j) = x + ∑ j ∈ Jᶜ, u j := by
      rw [← sum_add_sum_compl J]
      abel
    rw [eq]
    exact hx Jᶜ
  · rintro ⟨x,hx⟩
    refine ⟨x - ∑ j, u j,fun J => ?_⟩
    have eq : x - (∑ j, u j) + (∑ j ∈ J, u j) = x - ∑ j ∈ Jᶜ, u j := by
      rw [← sum_add_sum_compl J]
      abel
    rw [eq]
    exact (mem_remain_finset _ _ _).mp hx Jᶜ

theorem failure_le_tail (S : Set G) (k : ℕ) {t : ℝ}
    (tiny : (Fintype.card G : ℝ) * t ≤ 1) :
    density {u : Fin k → G | ¬ Covers S u} ≤ tail Sᶜ k t := by
  apply density_mono
  intro u hu
  have nonempty := (failure_iff S u).mp hu
  have pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  exact le_of_mul_le_mul_left (tiny.trans (one_le_card_mul _ nonempty)) pos

theorem cover_pow (S : Set G) (k : ℕ) {b : ℝ} (hb : 0 < b)
    (tiny : (Fintype.card G : ℝ) * b^(2^k : ℕ) ≤ 1) :
    density {u : Fin k → G | ¬ Covers S u} ≤ (density Sᶜ / b)^2 :=
  (failure_le_tail S k tiny).trans (tail_pow Sᶜ k hb).1

theorem cover_after (S : Set G) (k r : ℕ) {b : ℝ} (hb : 0 < b)
    (tiny : (Fintype.card G : ℝ) * b^(2^k : ℕ) ≤ 1) :
    density {u : Fin (k+r) → G | ¬ Covers S u} ≤ density Sᶜ^(r+1) / b :=
  (failure_le_tail S (k+r) tiny).trans (tail_after Sᶜ k r hb)

theorem half_power {p : ℝ} (hp : 0 ≤ p) (up : p ≤ 1) (m : ℕ)
    (enough : 1 ≤ (m : ℝ) * p) : (1-p)^m ≤ 1/2 := by
  have many : (2 : ℝ) ≤ (1+p)^m := by
    refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ p by linarith) m)
    linarith
  have mul : (1-p)^m * (1+p)^m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr up) (by linarith))
      (by nlinarith [sq_nonneg p])
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr <|
    (mul_le_mul_of_nonneg_left many (pow_nonneg (sub_nonneg.mpr up) m)).trans mul

theorem cover_dyadic (S : Set G) (k m t : ℕ)
    (size : Fintype.card G ≤ 2^(2^k : ℕ))
    (mass : 1 ≤ (m : ℝ) * density S) :
    density {u : Fin (k + m*(t+1)) → G | ¬ Covers S u} ≤ (1/2 : ℝ)^t := by
  have tiny : (Fintype.card G : ℝ) * (1/2 : ℝ)^(2^k : ℕ) ≤ 1 := by
    rw [div_pow, one_pow, ← div_eq_mul_one_div]
    rw [div_le_one (by positivity)]
    exact_mod_cast size
  refine (cover_after S k (m*(t+1)) (by norm_num : (0:ℝ)<1/2) tiny).trans ?_
  have half : density Sᶜ ^ m ≤ 1/2 := by
    rw [density_compl]
    exact half_power (density_nonneg _) (density_le_one _) m mass
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<1/2),pow_succ, pow_mul, ← pow_succ]
  exact (mul_le_of_le_one_right (pow_nonneg (pow_nonneg (density_nonneg Sᶜ) m) (t+1)) (density_le_one _)).trans
    (pow_le_pow_left₀ (pow_nonneg (density_nonneg _) m) half _)

omit [Fintype G] in
theorem last_step (B : Set G) {k : ℕ} (u : Fin k → G) (v : G) :
    remain B (Fin.cons v u) = step (remain B u) v := by
  ext x
  rw [remain_cons,mem_step]
  simp only [mem_remain,mem_step]
  constructor
  · intro h
    refine ⟨fun s => (h s).1,fun s => ?_⟩
    rw [sub_right_comm]
    exact (h s).2
  · rintro ⟨a,b⟩ s
    refine ⟨a s,?_⟩
    rw [sub_right_comm]
    exact b s

theorem tail_after_mean (B : Set G) (k r : ℕ) {b : ℝ} (hb : 0 < b) :
    tail B (k+r) (b^(2^k : ℕ)) ≤ (𝔼 u : Fin r → G, density (remain B u)) / b := by
  induction r generalizing B with
  | zero => simpa [remain] using (tail_pow B k hb).2
  | succ r ih =>
    rw [← Nat.add_assoc,tail_succ,mean_cons,expect_div]
    simp only [remain_cons]
    exact expect_le_expect fun v _ => ih (step B v)

def smooth : {r : ℕ} → (G → ℝ) → (Fin r → G) → G → ℝ
  | 0, f, _, x => f x
  | r+1, f, u, x =>
    let g := smooth (r := r) f (fun i => u i.succ)
    (g x + g (x-u 0))/2

omit [Fintype G] in
theorem smooth_cons (f : G → ℝ) {k : ℕ} (v : G) (u : Fin k → G) (x : G) :
    smooth f (Fin.cons v u) x = (smooth f u x + smooth f u (x-v))/2 := by
  simp [smooth]

theorem mean_minus (f : G → ℝ) (v : G) : (𝔼 x, f (x-v)) = 𝔼 x, f x := by
  let e : G ≃ G := ⟨fun x => x-v, fun x => x+v,
    fun _ => sub_add_cancel _ _,fun _ => add_sub_cancel_right _ _⟩
  exact Fintype.expect_equiv e _ _ fun _ => rfl

theorem minus_mean (f : G → ℝ) (x : G) : (𝔼 v, f (x-v)) = 𝔼 v, f v := by
  let e : G ≃ G := ⟨fun v => x-v, fun v => x-v,
    fun _ => sub_sub_cancel x _,fun _ => sub_sub_cancel x _⟩
  exact Fintype.expect_equiv e _ _ fun _ => rfl

theorem smooth_mean (f : G → ℝ) {k : ℕ} (u : Fin k → G) :
    (𝔼 x, smooth f u x) = 𝔼 x, f x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [smooth, ← expect_div, expect_add_distrib]
    rw [mean_minus,ih]
    ring

theorem smooth_square_step (g : G → ℝ) (h : (𝔼 x, g x) = 0) :
    (𝔼 v, 𝔼 x, ((g x + g (x-v))/2)^2) = (𝔼 x, (g x)^2)/2 := by
  have one (x : G) :
      (𝔼 v, ((g x + g (x-v))/2)^2) = ((g x)^2 + (𝔼 v, (g v)^2))/4 := by
    have eq (a b : ℝ) : ((a+b)/2)^2 = (a^2 + 2*a*b + b^2)/4 := by ring
    simp only [eq,← expect_div,expect_add_distrib,← mul_expect,Fintype.expect_const]
    rw [minus_mean g x, minus_mean (fun v => (g v)^2) x, h]
    ring
  rw [expect_comm]
  simp only [one, ← expect_div,expect_add_distrib,Fintype.expect_const]
  ring

theorem smooth_square (f : G → ℝ) (h : (𝔼 x, f x) = 0) (k : ℕ) :
    (𝔼 u : Fin k → G, 𝔼 x, (smooth f u x)^2) = (𝔼 x, (f x)^2)/2^k := by
  induction k with
  | zero => simp [smooth]
  | succ k ih =>
    rw [mean_cons,expect_comm]
    have single (u : Fin k → G) :
        (𝔼 v, 𝔼 x, (smooth f (Fin.cons v u) x)^2) = (𝔼 x, (smooth f u x)^2)/2 := by
      simp only [smooth_cons]
      exact smooth_square_step _ ((smooth_mean f u).trans h)
    simp only [single,← expect_div]
    rw [ih,pow_succ,div_div]

def centered (S : Set G) (x : G) : ℝ := flag (x ∈ S) - density S

theorem centered_zero (S : Set G) : (𝔼 x, centered S x) = 0 := by
  simp only [centered, expect_sub_distrib, Fintype.expect_const, density, sub_self]

theorem centered_square (S : Set G) :
    (𝔼 x, (centered S x)^2) = density S * (1-density S) := by
  have one (x : G) :
      (centered S x)^2 = (1-2*density S) * flag (x ∈ S) + density S ^ 2 := by
    unfold centered
    by_cases hx : x ∈ S <;> simp [hx]
    ring
  simp only [one,expect_add_distrib,Fintype.expect_const,← mul_expect]
  unfold density
  ring

theorem missed_value (S : Set G) {k : ℕ} (u : Fin k → G) {x : G} (hx : x ∈ remain Sᶜ u) :
    smooth (centered S) u x = -density S := by
  induction k generalizing x with
  | zero =>
    have h : x ∉ S := hx
    simp [smooth,centered,h]
  | succ k ih =>
    let w := fun i : Fin k => u i.succ
    have eq : u = Fin.cons (u 0) w := by
      ext j
      cases j using Fin.cases <;> simp [w]
    rw [eq,last_step,mem_step] at hx
    rw [eq,smooth_cons,ih w hx.1, ih w hx.2]
    ring

theorem missed_mass (S : Set G) (k : ℕ) :
    (𝔼 u : Fin k → G, density (remain Sᶜ u)) * (density S)^2 ≤
    density S * (1-density S) / 2^k := by
  rw [← centered_square, ← smooth_square (centered S) (centered_zero S),expect_mul]
  refine expect_le_expect fun u _ => ?_
  rw [density,expect_mul]
  refine expect_le_expect fun x _ => ?_
  by_cases h : x ∈ remain Sᶜ u
  · rw [flag_yes h, missed_value S u h,one_mul,neg_sq]
  · rw [flag_no h,zero_mul]
    exact sq_nonneg _

theorem missed_rate (S : Set G) (k : ℕ) (hp : 0 < density S) :
    (𝔼 u : Fin k → G, density (remain Sᶜ u)) ≤
      (1-density S) / (2^k * density S) := by
  have main := (le_div_iff₀ (by positivity : (0:ℝ)<2^k)).mp (missed_mass S k)
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ hp
  exact le_trans (le_of_eq (by ring)) main

theorem cover_bound (S : Set G) (k r : ℕ) (hp : 0 < density S)
    {b : ℝ} (hb : 0 < b) (tiny : (Fintype.card G : ℝ) * b^(2^k : ℕ) ≤ 1) :
    density {u : Fin (k+r) → G | ¬ Covers S u} ≤
      (1-density S) / (2^r * density S) / b := by
  refine (failure_le_tail S (k+r) tiny).trans ((tail_after_mean Sᶜ k r hb).trans ?_)
  exact div_le_div_of_nonneg_right (missed_rate S r hp) hb.le

theorem cover_log (S : Set G) (k n t : ℕ)
    (size : Fintype.card G ≤ 2^(2^k : ℕ))
    (mass : 1 ≤ (2:ℝ)^n * density S) :
    density {u : Fin (k+(n+t+1)) → G | ¬ Covers S u} ≤ (1/2 : ℝ)^t := by
  have tiny : (Fintype.card G : ℝ) * (1/2 : ℝ)^(2^k : ℕ) ≤ 1 := by
    rw [div_pow, one_pow, ← div_eq_mul_one_div, div_le_one (by positivity)]
    exact_mod_cast size
  have hp : 0 < density S := by
    by_contra! h
    exact (not_le.mpr zero_lt_one) (mass.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
  refine (cover_bound S k (n+t+1) hp (by norm_num : (0:ℝ)<1/2) tiny).trans ?_
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<1/2), div_le_iff₀ (by positivity), ← pow_succ]
  refine (sub_le_self (1:ℝ) hp.le).trans (mass.trans_eq ?_)
  symm
  calc
    _ = ((1/2 : ℝ)^(t+1) * 2^(t+1)) * (2^n * density S) := by
      rw [Nat.add_assoc n t 1, pow_add]
      ring
    _ = _ := by rw [← mul_pow]; norm_num

#print axioms mean_step
#print axioms conditional_step
#print axioms misses
#print axioms markov_step
#print axioms tail_pow
#print axioms tail_after
#print axioms cover_dyadic
#print axioms smooth_square
#print axioms missed_rate
#print axioms cover_log
end BeeKEM.Research.FreshProbability.RandomShifts
end

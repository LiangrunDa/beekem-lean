import Scratch.BeeKEMPPT.Research.fresh_machine.Particle

namespace BeeKEM.Particle

open Finset

noncomputable section

variable {X : Type} {n : ℕ} {a m B C b k : ℝ}

def loss (a x : ℝ) : ℝ := (max (a-x) 0)^2

theorem loss_pos (a x : ℝ) : 0 ≤ loss a x := sq_nonneg _

theorem loss_anti (a : ℝ) {x y : ℝ} (xy : x ≤ y) : loss a y ≤ loss a x :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left xy _) le_rfl) _

theorem loss_small {x : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hm : a ≤ m) :
    m * loss a x ≤ a * (m-x)^2 := by
  unfold loss
  rcases le_total a x with ax|xa
  · rw [max_eq_right (sub_nonpos.mpr ax), zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg ha (sq_nonneg _)
  · rw [max_eq_left (sub_nonneg.mpr xa), sq, sq, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith : a-x ≤ m-x) (sub_nonneg.mpr xa)
      (mul_nonneg ha (sub_nonneg.mpr (xa.trans hm)))
    · nlinarith [mul_le_mul_of_nonneg_right hm hx]

theorem loss_square (a x : ℝ) : loss a x ≤ (a-x)^2 := by
  unfold loss
  rcases le_total a x with ax|xa
  · rw [max_eq_right (sub_nonpos.mpr ax), zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [max_eq_left (sub_nonneg.mpr xa)]

theorem centered (u : Law X) (a : ℝ) (h : X → ℝ) :
    u.E (fun x ↦ (a - h x)^2) = (a - u.E h)^2 + variance u h := by
  have e : ∀ x, (a - h x)^2 = (-a + h x)^2 := fun x ↦ by ring
  simp only [e, Law.expand, variance]
  ring

theorem estimate_loss (u : Law X) (h : X → ℝ) (hh : ∀ x, 0 ≤ h x)
    (ha : 0 < a) (hb : 0 ≤ b) (small : variance u h ≤ b * u.E h) :
    u.E (fun x ↦ loss a (h x)) ≤ loss a (u.E h) + b * a := by
  rcases le_total (u.E h) a with ma|am
  · have z := u.mono fun x ↦ loss_square a (h x)
    rw [centered] at z
    refine z.trans (add_le_add ?_ (small.trans (mul_le_mul_of_nonneg_left ma hb)))
    rw [loss, max_eq_left (sub_nonneg.mpr ma)]
  · have z := u.mono fun x ↦ loss_small (hh x) ha.le am
    rw [Law.scale, Law.scale, centered, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at z
    apply le_of_mul_le_mul_left _ (ha.trans_le am)
    refine z.trans ((mul_le_mul_of_nonneg_left small ha.le).trans ?_)
    have l := mul_nonneg (ha.le.trans am) (loss_pos a (u.E h))
    linarith

theorem value_pos {z : ℝ} (hz : 0 ≤ z) {h : X → ℝ} (hh : ∀ x, 0 ≤ h x)
    (x : Fin (n+1) → X) : (0:ℝ) ≤ (Pool.mk z x).value h :=
  mul_nonneg (div_nonneg hz (by positivity)) (sum_nonneg fun _ _ ↦ hh _)

theorem variance_bdd (u : Law X) (h : X → ℝ)
    (hh : ∀ x, 0 ≤ h x) (le : ∀ x, h x ≤ C) :
    variance u h ≤ C * u.E h := by
  have e := u.mono fun x ↦ show (h x)^2 ≤ C * h x from by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le x) (hh x)
  rw [Law.scale] at e
  exact (sub_le_self _ (sq_nonneg _)).trans e

theorem sample_loss (u : Law X) (h : X → ℝ) {z : ℝ}
    (hz : 0 ≤ z) (hzB : z ≤ B) (ha : 0 < a) (hC : 0 ≤ C)
    (hh : ∀ x, 0 ≤ h x) (le : ∀ x, h x ≤ C) (n : ℕ) :
    (sample n u z).E (fun x ↦ loss a (x.value h)) ≤
      loss a (z * u.E h) + B*C/(n+1 : ℝ) * a := by
  have vz : variance (sample n u z) (fun x ↦ x.value h) ≤
      B*C/(n+1 : ℝ) * (sample n u z).E (fun x ↦ x.value h) := by
    rw [variance, sample_second, sample_first, add_sub_cancel_left]
    refine (mul_le_mul_of_nonneg_left (variance_bdd u h hh le)
      (by positivity : 0 ≤ z^2 / (n+1 : ℝ))).trans ?_
    calc
      _ = z*C/(n+1 : ℝ) * (z * u.E h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hzB hC) (by positivity))
        (mul_nonneg hz (u.pos hh))
  have hB := hz.trans hzB
  have w := estimate_loss (u.iid (n+1)) (fun x ↦ (Pool.mk z x).value h)
    (value_pos hz hh) ha (by positivity : 0 ≤ B*C/(n+1 : ℝ)) vz
  change (sample n u z).E (fun x ↦ loss a (x.value h)) ≤
    loss a ((sample n u z).E (fun x ↦ x.value h)) + _ at w
  rwa [sample_first] at w

def flow (C k : ℝ) : List (Stage X) → X → ℝ
  | [] => fun _ ↦ k
  | g :: t => fun x ↦ min C (g.back (flow C k t) x)

theorem flow_nonneg (hC : 0 ≤ C) (hk : 0 ≤ k) (t : List (Stage X)) (x : X) :
    0 ≤ flow C k t x := by
  induction t generalizing x with
  | nil => exact hk
  | cons g t ih =>
    exact le_min hC (mul_nonneg (g.positive x).le ((g.move x).pos ih))

theorem flow_bdd (hk : k ≤ C) (t : List (Stage X)) (x : X) :
    flow C k t x ≤ C := by
  cases t with
  | nil => exact hk
  | cons g t => exact min_le_left _ _

theorem value_mono {x : Pool n X} (hx : 0 ≤ x.z) {f g : X → ℝ}
    (fg : ∀ y, f y ≤ g y) : x.value f ≤ x.value g :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun _ _ ↦ fg _)) (div_nonneg hx (by positivity))

theorem value_const (x : Pool n X) (k : ℝ) : x.value (fun _ ↦ k) = x.z * k := by
  simp [Pool.value]
  field_simp

theorem sample_le (u : Law X) (z : ℝ) {f g : Pool n X → ℝ}
    (le : ∀ x, x.z = z → f x ≤ g x) :
    (sample n u z).E f ≤ (sample n u z).E g :=
  (u.iid (n+1)).mono (fun x ↦ le ⟨z,x⟩ rfl)

def survive (B : ℝ) : List (Stage X) → Pool n X → ℝ
  | [], _ => 1
  | g :: t, x =>
    if x.value g.gain ≤ B then (step g x).E (survive B t) else 0

theorem survive_nonneg (B : ℝ) (t : List (Stage X)) (x : Pool n X) :
    0 ≤ survive B t x := by
  induction t generalizing x with
  | nil => exact zero_le_one
  | cons g t ih =>
    rw [survive]
    split
    · exact Law.pos _ ih
    · exact le_rfl

theorem survive_bdd (B : ℝ) (t : List (Stage X)) (x : Pool n X) :
    survive B t x ≤ 1 := by
  induction t generalizing x with
  | nil => exact le_rfl
  | cons g t ih =>
    rw [survive]
    split
    · exact (Law.mono _ ih).trans (Law.const _ 1).le
    · exact zero_le_one

theorem survives_loss (ha : 0 < a) (hk : 0 ≤ k) (hkC : k ≤ C)
    (t : List (Stage X)) (x : Pool n X) (hx : 0 ≤ x.z) (hB : x.z ≤ B) :
    loss a (B*k) * survive B t x ≤
      loss a (x.value (flow C k t)) + t.length * (B*C/(n+1 : ℝ) * a) := by
  induction t generalizing x with
  | nil =>
    simp only [survive, flow, value_const, List.length_nil, Nat.cast_zero, zero_mul,
      mul_one, add_zero]
    exact loss_anti a (mul_le_mul_of_nonneg_right hB hk)
  | cons g t ih =>
    have hB0 := hx.trans hB
    have hC := hk.trans hkC
    rw [survive]
    split
    next low =>
      have hz : 0 ≤ x.value g.gain := value_pos hx (fun y ↦ (g.positive y).le) _
      have q := sample_le (choose g x) (x.value g.gain)
        (f := fun y : Pool n X ↦ loss a (B*k) * survive B t y)
        (g := fun y ↦ loss a (y.value (flow C k t)) + t.length * (B*C/(n+1 : ℝ) * a))
        fun y hy ↦ ih y (hz.trans hy.ge) (hy.le.trans low)
      rw [Law.scale, Law.add, Law.const] at q
      have w := sample_loss (choose g x) (flow C k t) hz low ha hC
        (flow_nonneg hC hk t) (flow_bdd hkC t) n
      rw [normal] at w
      have p := loss_anti a (value_mono hx (f := flow C k (g :: t))
        (g := g.back (flow C k t)) fun _ ↦ min_le_right _ _)
      rw [step]
      refine q.trans ?_
      rw [List.length_cons, Nat.cast_succ]
      linarith
    next high =>
      rw [mul_zero]
      exact add_nonneg (loss_pos _ _) (by positivity)

def trigger (n : ℕ) (u : Law X) (B : ℝ) (t : List (Stage X)) : ℝ :=
  1 - (sample n u 1).E (survive B t)

theorem trigger_nonneg (n : ℕ) (u : Law X) (B : ℝ) (t : List (Stage X)) :
    0 ≤ trigger n u B t :=
  sub_nonneg.mpr ((Law.mono _ (survive_bdd B t)).trans (Law.const _ 1).le)

theorem stopped_loss (n : ℕ) (u : Law X) (t : List (Stage X))
    (ha : 0 < a) (hB : 1 ≤ B) (hk : 0 ≤ k) (hkC : k ≤ C)
    (lower : a ≤ u.E (flow C k t)) :
    loss a (B*k) * (1 - trigger n u B t) ≤
      (t.length + 1 : ℝ) * (B*C/(n+1 : ℝ) * a) := by
  have hC := hk.trans hkC
  have q := sample_le u 1
    (f := fun y : Pool n X ↦ loss a (B*k) * survive B t y)
    (g := fun y ↦ loss a (y.value (flow C k t)) + t.length * (B*C/(n+1 : ℝ) * a))
    fun y hy ↦ survives_loss ha hk hkC t y (zero_le_one.trans hy.ge) (hy.le.trans hB)
  rw [Law.scale, Law.add, Law.const] at q
  have w := sample_loss u (flow C k t) zero_le_one hB ha hC
    (flow_nonneg hC hk t) (flow_bdd hkC t) n
  rw [one_mul, loss, max_eq_right (sub_nonpos.mpr lower), zero_pow (by decide : 2 ≠ 0)] at w
  rw [trigger, sub_sub_cancel]
  linarith

theorem reservoir (n : ℕ) (u : Law X) (t : List (Stage X))
    (hB : 1 ≤ B) (hk : 0 ≤ k) (hkC : k ≤ C) :
    min 1 (u.E (flow C k t)) ≤
      2 * B * k + 4 * (t.length + 1 : ℝ) * (B*C/(n+1 : ℝ)) + trigger n u B t := by
  let s := min 1 (u.E (flow C k t))
  have hB0 := zero_le_one.trans hB
  have hC := hk.trans hkC
  have hp := trigger_nonneg n u B t
  have hq : 0 ≤ 4 * (t.length + 1 : ℝ) * (B*C/(n+1 : ℝ)) := by positivity
  rcases le_or_gt s (2 * B * k) with l|l
  · exact l.trans ((le_add_of_nonneg_right hq).trans (le_add_of_nonneg_right hp))
  have hs : 0 < s := lt_of_le_of_lt (by positivity) l
  have hr := stopped_loss n u t hs hB hk hkC (min_le_right _ _)
  have ht : 0 ≤ 1 - trigger n u B t := by
    rw [trigger, sub_sub_cancel]
    exact Law.pos _ (survive_nonneg B t)
  have hw : (s/2)^2 ≤ loss s (B*k) :=
    pow_le_pow_left₀ (by positivity) (le_max_of_le_left (by linarith)) _
  have hf := (mul_le_mul_of_nonneg_right hw ht).trans hr
  have h1 : s * trigger n u B t ≤ trigger n u B t :=
    mul_le_of_le_one_left hp (min_le_left _ _)
  have hd : s * (1 - trigger n u B t) ≤
      4 * (t.length + 1 : ℝ) * (B*C/(n+1 : ℝ)) := by
    apply le_of_mul_le_mul_left _ hs
    linarith
  change s ≤ _
  linarith [show 0 ≤ 2 * B * k by positivity]

inductive Policy (X : Type) where
  | done
  | flip (left right : Stage X) (fair : ∀ x, left.gain x + right.gain x = 2)
      (lo hi : Policy X)

def Policy.avg : Policy X → (List (Stage X) → ℝ) → ℝ
  | .done, f => f []
  | .flip g d _ q r, f =>
    (2:ℝ)⁻¹ * (q.avg (fun t ↦ f (g :: t)) + r.avg (fun t ↦ f (d :: t)))

theorem avg_const (p : Policy X) (a : ℝ) : p.avg (fun _ ↦ a) = a := by
  induction p with
  | done => rfl
  | flip _ _ _ _ _ ih ij =>
    rw [Policy.avg, ih, ij]
    ring

theorem avg_sub (p : Policy X) (a : ℝ) (f : List (Stage X) → ℝ) :
    p.avg (fun t ↦ a - f t) = a - p.avg f := by
  induction p generalizing f with
  | done => rfl
  | flip _ _ _ _ _ ih ij =>
    rw [Policy.avg, ih, ij, Policy.avg]
    ring

theorem interchange {Y : Type} (p : Policy X) (u : Law Y) (f : List (Stage X) → Y → ℝ) :
    p.avg (fun t ↦ u.E (f t)) = u.E fun y ↦ p.avg fun t ↦ f t y := by
  induction p generalizing f with
  | done => rfl
  | flip _ _ _ _ _ ih ij =>
    simp only [Policy.avg, Law.scale, Law.add]
    rw [ih, ij]

theorem safe_one (g : Stage X) (p : Policy X) (x : Pool n X)
    (ih : ∀ y : Pool n X, 0 ≤ y.z →
      B * (1 - p.avg (fun t ↦ survive B t y)) ≤ y.z)
    (hx : 0 ≤ x.z) :
    B * (1 - p.avg (fun t ↦ survive B (g :: t) x)) ≤ x.value g.gain := by
  by_cases test : x.value g.gain ≤ B
  · have hz : 0 ≤ x.value g.gain := value_pos hx (fun y ↦ (g.positive y).le) _
    have u := sample_le (choose g x) (x.value g.gain)
      (f := fun y : Pool n X ↦ B * (1 - p.avg (fun t ↦ survive B t y)))
      (g := fun _ ↦ x.value g.gain)
      fun y hy ↦ (ih y (hz.trans hy.ge)).trans hy.le
    rw [Law.scale, Law.sub, Law.const, Law.const] at u
    simp only [survive, ite_eq_left test, step]
    rwa [interchange]
  · simp only [survive, ite_eq_right test, avg_const, sub_zero, mul_one]
    exact (not_le.mp test).le

theorem combine {g d : Stage X} (fair : ∀ y, g.gain y + d.gain y = 2) (x : Pool n X) :
    x.value g.gain + x.value d.gain = x.z * 2 := by
  rw [← value_const]
  unfold Pool.value
  rw [← mul_add, ← sum_add_distrib]
  simp only [fair]

theorem safe_policy (p : Policy X) (x : Pool n X) (hx : 0 ≤ x.z) :
    B * (1 - p.avg (fun t ↦ survive B t x)) ≤ x.z := by
  induction p generalizing x with
  | done =>
    rw [Policy.avg, survive, sub_self, mul_zero]
    exact hx
  | flip g d fair q r iq ir =>
    rw [Policy.avg]
    linarith [safe_one g q x iq hx, safe_one d r x ir hx, combine fair x]

theorem ideal (n : ℕ) (u : Law X) (p : Policy X) (B : ℝ) :
    B * p.avg (trigger n u B) ≤ 1 := by
  have w := sample_le u 1
    (f := fun y : Pool n X ↦ B * (1 - p.avg (fun t ↦ survive B t y)))
    (g := fun _ ↦ 1)
    fun y hy ↦ (safe_policy p y (zero_le_one.trans hy.ge)).trans hy.le
  rw [Law.scale, Law.sub, Law.const] at w
  unfold trigger
  rw [avg_sub, interchange]
  exact w

end

end BeeKEM.Particle

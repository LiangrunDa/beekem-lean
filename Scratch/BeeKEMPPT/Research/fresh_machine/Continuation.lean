import Scratch.BeeKEMPPT.Research.fresh_machine.Reservoir

namespace BeeKEM.Particle

open Real

noncomputable section

variable {X : Type}

abbrev Reward (X : Type) := Stage X → X → ℝ

def walk (e : Reward X) : List (Stage X) → X → Law ℝ
  | [], _ => Law.pure 0
  | g :: t, x => (g.move x).bind fun y ↦
    (walk e t y).map fun r ↦ max 0 (e g x + r)

def credit (e : Reward X) (t : List (Stage X)) (x : X) : ℝ := (walk e t x).E id

def debt (e : Reward X) (b : ℝ) (t : List (Stage X)) (x : X) : ℝ :=
  (walk e t x).E fun r ↦ max 0 (r - b)

theorem credit_pos (e : Reward X) (t : List (Stage X)) (x : X) : 0 ≤ credit e t x := by
  cases t with
  | nil => exact le_rfl
  | cons g t =>
    exact (g.move x).pos fun y ↦
      (walk e t y).pos (f := fun r ↦ max 0 (e g x+r)) fun _ ↦ le_max_left _ _

theorem debt_pos (e : Reward X) (b : ℝ) (t : List (Stage X)) (x : X) :
    0 ≤ debt e b t x := Law.pos _ fun _ ↦ le_max_left _ _

theorem credit_upper (e : Reward X) (b : ℝ) (t : List (Stage X)) (x : X) :
    credit e t x ≤ b + debt e b t x := by
  have w := (walk e t x).mono
    (f := id) (g := fun r ↦ b + max 0 (r - b))
    fun r ↦ show r ≤ b + max 0 (r-b) by linarith [le_max_right 0 (r-b)]
  rw [Law.add, Law.const] at w
  exact w

theorem credit_lower (e : Reward X) (g : Stage X) (t : List (Stage X)) (x : X) :
    e g x + (g.move x).E (credit e t) ≤ credit e (g :: t) x := by
  have w := (g.move x).mono
    (f := fun y ↦ (walk e t y).E fun r ↦ e g x+id r)
    (g := fun y ↦ (walk e t y).E fun r ↦ max 0 (e g x+r))
    fun y ↦ (walk e t y).mono fun _ ↦ le_max_right _ _
  simp only [Law.add, Law.const] at w
  exact w

def power : List (Stage X) → X → ℝ
  | [], _ => 1
  | g :: t, x => 1 + g.back (power t) x

theorem walk_power (e : Reward X) (he : ∀ g x, exp (e g x) ≤ g.gain x)
    (t : List (Stage X)) (x : X) : (walk e t x).E exp ≤ power t x := by
  induction t generalizing x with
  | nil => exact exp_zero.le
  | cons g t ih =>
    change (g.move x).E (fun y ↦ (walk e t y).E fun r ↦ exp (max 0 (e g x+r))) ≤
      1 + g.gain x * (g.move x).E (power t)
    have h (r : ℝ) : exp (max 0 (e g x+r)) ≤ 1 + g.gain x * exp r := by
      rcases max_choice 0 (e g x+r) with k|k
      · rw [k, exp_zero]
        exact le_add_of_nonneg_right (mul_pos (g.positive _) (exp_pos _)).le
      · rw [k, exp_add]
        exact (mul_le_mul_of_nonneg_right (he g x) (exp_pos _).le).trans
          (le_add_of_nonneg_left zero_le_one)
    have w := (g.move x).mono fun y ↦ (walk e t y).mono h
    simp only [Law.add, Law.const, Law.scale] at w
    exact w.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      ((g.move x).mono ih) (g.positive _).le) _)

theorem debt_power (e : Reward X) (he : ∀ g x, exp (e g x) ≤ g.gain x)
    (b : ℝ) (t : List (Stage X)) (x : X) : debt e b t x ≤ exp (-b) * power t x := by
  have h (r : ℝ) : max 0 (r-b) ≤ exp (-b) * exp r := by
    rw [← exp_add, add_comm, ← sub_eq_add_neg]
    exact max_le (exp_pos _).le (by linarith [add_one_le_exp (r-b)])
  have w := (walk e t x).mono h
  rw [Law.scale] at w
  exact w.trans (mul_le_mul_of_nonneg_left (walk_power e he t x) (exp_pos _).le)

def Policy.depth : Policy X → ℕ
  | .done => 0
  | .flip _ _ _ l r => max l.depth r.depth + 1

theorem average_mono (p : Policy X) {f g : List (Stage X) → ℝ} (h : ∀ t, f t ≤ g t) :
    p.avg f ≤ p.avg g := by
  induction p generalizing f g with
  | done => exact h []
  | flip i j _ _ _ ih ij =>
    rw [Policy.avg, Policy.avg]
    exact mul_le_mul_of_nonneg_left (add_le_add (ih (fun t ↦ h (i :: t)))
      (ij (fun t ↦ h (j :: t)))) (by norm_num)

theorem average_affine (p : Policy X) (a b : ℝ) (f : List (Stage X) → ℝ) :
    p.avg (fun t ↦ a + b * f t) = a + b * p.avg f := by
  induction p generalizing f with
  | done => rfl
  | flip _ _ _ _ _ ih ij =>
    rw [Policy.avg, ih, ij, Policy.avg]
    ring

theorem branch_power (p : Policy X) (g : Stage X) {d : ℝ}
    (ih : ∀ x, p.avg (fun t ↦ power t x) ≤ d) (x : X) :
    p.avg (fun t ↦ power (g :: t) x) ≤ 1 + g.gain x * d := by
  simp only [power, Stage.back]
  rw [average_affine, interchange]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (((g.move x).mono ih).trans (Law.const _ _).le) (g.positive _).le) _

theorem average_power (p : Policy X) (x : X) :
    p.avg (fun t ↦ power t x) ≤ p.depth + (1:ℝ) := by
  induction p generalizing x with
  | done => simp [Policy.avg, Policy.depth, power]
  | flip g d fair q r iq ir =>
    let h : ℝ := ((max q.depth r.depth : ℕ) : ℝ) + 1
    have qh : (q.depth:ℝ) + 1 ≤ h := by
      exact add_le_add_left (Nat.cast_le.mpr (le_max_left _ _)) _
    have rh : (r.depth:ℝ) + 1 ≤ h := by
      exact add_le_add_left (Nat.cast_le.mpr (le_max_right _ _)) _
    have v := branch_power q g (fun y ↦ (iq y).trans qh) x
    have w := branch_power r d (fun y ↦ (ir y).trans rh) x
    rw [Policy.avg, Policy.depth, Nat.cast_succ]
    change _ ≤ h + 1
    linarith [congrArg (fun a ↦ a*h) (fair x)]

theorem average_tail (e : Reward X) (he : ∀ g x, exp (e g x) ≤ g.gain x)
    (b : ℝ) (p : Policy X) (u : Law X) :
    p.avg (fun t ↦ u.E (debt e b t)) ≤ exp (-b) * (p.depth + (1:ℝ)) := by
  rw [interchange]
  have w (x : X) : p.avg (fun t ↦ debt e b t x) ≤ exp (-b) * (p.depth + (1:ℝ)) := by
    have z := average_affine p 0 (exp (-b)) (fun t ↦ power t x)
    simp only [zero_add] at z
    refine (average_mono p (fun t ↦ debt_power e he b t x)).trans ?_
    rw [z]
    exact mul_le_mul_of_nonneg_left (average_power _ _) (exp_pos _).le
  exact (u.mono w).trans (u.const _).le

structure Tick (X : Type) where
  stage : Stage X
  actual : Law X
  reset : Law X
  coefficient : ℝ

def rest (s : Tick X) : (X → ℝ) → ℝ := (s.actual.bind s.stage.move).E

def bill (e : Reward X) : List (Tick X) → ℝ
  | [] => 0
  | x :: t => x.actual.E (e x.stage) + bill e t

def discrepancy (e : Reward X) : List (Tick X) → ((X → ℝ) → ℝ) → ℝ
  | [], _ => 0
  | x :: t, before =>
    let w := credit e ((x :: t).map Tick.stage)
    (x.actual.E w - before w - x.coefficient * x.reset.E w) + discrepancy e t (rest x)

def fee : List (Tick X) → ℝ
  | [] => 0
  | x :: t => max 0 x.coefficient + fee t

def overflow (e : Reward X) (b : ℝ) : List (Tick X) → ℝ
  | [] => 0
  | x :: t => max 0 x.coefficient * x.reset.E (debt e b ((x :: t).map Tick.stage))
      + overflow e b t

theorem credit_pay (e : Reward X) (t : List (Stage X)) (x : Tick X) :
    x.actual.E (e x.stage) + rest x (credit e t) ≤
      x.actual.E (credit e (x.stage :: t)) := by
  have w := x.actual.mono (credit_lower e x.stage t)
  rw [Law.add] at w
  exact w

theorem reset_pay (e : Reward X) (t : List (Stage X)) (x : Tick X) (b : ℝ) :
    x.coefficient * x.reset.E (credit e t) ≤
      max 0 x.coefficient * (b + x.reset.E (debt e b t)) := by
  have w := x.reset.mono (credit_upper e b t)
  rw [Law.add, Law.const] at w
  exact mul_le_mul (le_max_right _ _) w (x.reset.pos (credit_pos _ _)) (le_max_left _ _)

theorem signed (e : Reward X) (b : ℝ) (t : List (Tick X)) (before : (X → ℝ) → ℝ)
    (zero : before (fun _ ↦ 0) = 0) :
    bill e t ≤ before (credit e (t.map Tick.stage)) +
      discrepancy e t before + fee t * b + overflow e b t := by
  induction t generalizing before with
  | nil =>
    change 0 ≤ before (fun _ ↦ 0) + 0 + 0*b + 0
    simp [zero]
  | cons x t ih =>
    have z : rest x (fun _ ↦ 0) = 0 := Law.const _ _
    have w := ih (rest x) z
    have h := reset_pay e (x.stage :: t.map Tick.stage) x b
    simp only [bill, discrepancy, List.map_cons, fee, overflow]
    linarith [credit_pay e (t.map Tick.stage) x]

theorem signed_start (e : Reward X) (b : ℝ) (t : List (Tick X)) :
    bill e t ≤ discrepancy e t (fun _ ↦ 0) + fee t * b + overflow e b t := by
  simpa using signed e b t (fun _ ↦ 0) rfl

def short (e : Reward X) (b : ℝ) (t : List (Stage X)) (x : X) : ℝ :=
  (walk e t x).E fun r ↦ min b r

theorem split_credit (e : Reward X) (b : ℝ) (t : List (Stage X)) (x : X) :
    credit e t x = short e b t x + debt e b t x := by
  unfold credit short debt
  rw [← Law.add]
  congr 1
  funext r
  rcases le_total b r with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h), id_eq]
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), add_zero, id_eq]

def project (f : List (Stage X) → X → ℝ) :
    List (Tick X) → ((X → ℝ) → ℝ) → ℝ
  | [], _ => 0
  | x :: t, before =>
    let w := f ((x :: t).map Tick.stage)
    (x.actual.E w - before w) + project f t (rest x)

theorem projection (e : Reward X) (b : ℝ) (t : List (Tick X)) (before : (X → ℝ) → ℝ)
    (zero : before (fun _ ↦ 0) = 0)
    (plus : ∀ f g, before (fun x ↦ f x + g x) = before f + before g) :
    bill e t ≤ before (credit e (t.map Tick.stage)) +
      project (short e b) t before + project (debt e b) t before := by
  induction t generalizing before with
  | nil =>
    change 0 ≤ before (fun _ ↦ 0) + 0 + 0
    simp [zero]
  | cons x t ih =>
    have w := ih (rest x) (Law.const _ _) (Law.add _)
    have z := credit_pay e (t.map Tick.stage) x
    have heq : credit e (x.stage :: t.map Tick.stage) =
        fun y ↦ short e b (x.stage :: t.map Tick.stage) y +
          debt e b (x.stage :: t.map Tick.stage) y :=
      funext <| split_credit _ _ _
    rw [heq, Law.add] at z
    simp only [bill, project, List.map_cons, heq, plus]
    linarith

theorem projected_tail (e : Reward X) (b : ℝ) (t : List (Tick X)) :
    bill e t ≤ project (short e b) t (fun _ ↦ 0) + overflow e b t +
      max 0 (project (debt e b) t (fun _ ↦ 0) - overflow e b t) := by
  let y := project (debt e b) t (fun _ ↦ 0)
  have w := projection e b t (fun _ ↦ 0) rfl (fun _ _ ↦ (zero_add _).symm)
  change _ ≤ _ + _ + max 0 (y - _)
  dsimp only [y]
  linarith [le_max_right 0 (project (debt e b) t (fun _ ↦ 0) - overflow e b t)]

end

end BeeKEM.Particle

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace BeeKEMResearch.Coupling

variable {R C : Type} [Fintype R] [Fintype C]

noncomputable section

def row (W : R → C → ℝ) (x : R) : ℝ := ∑ y, W x y

def col (W : R → C → ℝ) (y : C) : ℝ := ∑ x, W x y

structure Network (R C : Type) [Fintype R] [Fintype C] where
  P : R → C → ℝ
  N : R → C → ℝ
  p0 : ∀ x y, 0 ≤ P x y
  n0 : ∀ x y, 0 ≤ N x y
  s : R → ℝ
  t : C → ℝ
  s0 : ∀ x, 0 ≤ s x
  t0 : ∀ y, 0 ≤ t y
  s1 : ∀ x, s x ≤ max (row P x) (row N x) - row N x
  t1 : ∀ y, t y ≤ max (col P y) (col N y) - col N y

namespace Network

variable (D : Network R C)

def dr (x : R) := max (row D.P x) (row D.N x)

def dc (y : C) := max (col D.P y) (col D.N y)

def gap := ∑ x, (row D.P x - row D.N x)

def lostRow := ∑ x, (D.dr x - row D.N x - D.s x)

def lostCol := ∑ y, (D.dc y - col D.N y - D.t y)

def input (b : C → ℝ) (x : R) := D.s x + ∑ y, D.N x y * b y

def active (b : C → ℝ) (x : R) := D.input b x / D.dr x

def arrive (b : C → ℝ) (y : C) := ∑ x, D.P x y * D.active b x

def step (b : C → ℝ) (y : C) := D.arrive b y / D.dc y

def reach : ℕ → C → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => D.step (reach k)

def store (b : C → ℝ) := ∑ y, col D.N y * b y

def sent (k : ℕ) := ∑ y, D.t y * D.reach k y

theorem dr_nonneg (x : R) : 0 ≤ D.dr x :=
  le_trans (Finset.sum_nonneg (fun y _ ↦ D.p0 x y)) (le_max_left _ _)

theorem dc_nonneg (y : C) : 0 ≤ D.dc y :=
  le_trans (Finset.sum_nonneg (fun x _ ↦ D.p0 x y)) (le_max_left _ _)

theorem active_nonneg {b : C → ℝ} (hb : ∀ y, 0 ≤ b y) (x : R) : 0 ≤ D.active b x :=
  div_nonneg (add_nonneg (D.s0 x)
    (Finset.sum_nonneg (fun y _ ↦ mul_nonneg (D.n0 x y) (hb y)))) (D.dr_nonneg x)

theorem input_le {b : C → ℝ} (hb : ∀ y, b y ≤ 1) (x : R) : D.input b x ≤ D.dr x := by
  have h : (∑ y, D.N x y * b y) ≤ row D.N x := by
    exact Finset.sum_le_sum (fun y _ ↦ mul_le_of_le_one_right (D.n0 x y) (hb y))
  unfold input dr
  linarith [D.s1 x]

theorem active_le {b : C → ℝ} (hb : ∀ y, b y ≤ 1) (x : R) : D.active b x ≤ 1 :=
  div_le_one_of_le₀ (D.input_le hb x) (D.dr_nonneg x)

theorem arrive_le {b : C → ℝ} (hb : ∀ y, b y ≤ 1) (y : C) : D.arrive b y ≤ D.dc y :=
  le_trans (Finset.sum_le_sum (fun x _ ↦ mul_le_of_le_one_right (D.p0 x y) (D.active_le hb x)))
    (le_max_left _ _)

theorem reach_nonneg (k : ℕ) (y : C) : 0 ≤ D.reach k y := by
  induction k generalizing y with
  | zero => exact le_rfl
  | succ k ih =>
    exact div_nonneg (Finset.sum_nonneg (fun x _ ↦
      mul_nonneg (D.p0 x y) (D.active_nonneg ih x))) (D.dc_nonneg y)

theorem reach_le (k : ℕ) (y : C) : D.reach k y ≤ 1 := by
  induction k generalizing y with
  | zero => exact zero_le_one
  | succ k ih => exact div_le_one_of_le₀ (D.arrive_le ih y) (D.dc_nonneg y)

theorem reach_mono (k : ℕ) (y : C) : D.reach k y ≤ D.reach (k + 1) y := by
  induction k generalizing y with
  | zero => exact D.reach_nonneg 1 y
  | succ k ih =>
    apply div_le_div_of_nonneg_right _ (D.dc_nonneg y)
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (D.p0 x y)
    apply div_le_div_of_nonneg_right _ (D.dr_nonneg x)
    exact add_le_add_right (Finset.sum_le_sum (fun u _ ↦
      mul_le_mul_of_nonneg_left (ih u) (D.n0 x u))) _

private theorem scale {a d : ℝ} (ha : a ≤ d) (hd : 0 ≤ d) : a ≤ d * (a / d) := by
  rcases hd.eq_or_lt with hd | hd
  · simpa [← hd] using ha
  · exact le_of_eq (mul_div_cancel₀ a hd.ne').symm

private theorem row_step (k : ℕ) (x : R) :
    D.input (D.reach k) x ≤
      row D.P x * D.active (D.reach k) x + (D.dr x - row D.P x) := by
  have h : D.input (D.reach k) x ≤ D.dr x * D.active (D.reach k) x :=
    scale (D.input_le (D.reach_le k) x) (D.dr_nonneg x)
  have h' : 0 ≤ D.dr x - row D.P x := sub_nonneg.mpr (le_max_left _ _)
  linarith [mul_le_of_le_one_right h' (D.active_le (D.reach_le k) x)]

private theorem col_step (k : ℕ) (y : C) :
    D.arrive (D.reach k) y ≤ D.t y * D.reach (k + 1) y +
      col D.N y * D.reach (k + 1) y + (D.dc y - col D.N y - D.t y) := by
  have h : D.arrive (D.reach k) y ≤ D.dc y * D.reach (k + 1) y :=
    scale (D.arrive_le (D.reach_le k) y) (D.dc_nonneg y)
  have h' : 0 ≤ D.dc y - col D.N y - D.t y := sub_nonneg.mpr (D.t1 y)
  linarith [mul_le_of_le_one_right h' (D.reach_le (k + 1) y)]

private theorem store_eq (k : ℕ) :
    (∑ x, ∑ y, D.N x y * D.reach k y) = D.store (D.reach k) := by
  rw [Finset.sum_comm]
  simp only [store, col, Finset.sum_mul]

private theorem arrive_eq (k : ℕ) :
    (∑ x, row D.P x * D.active (D.reach k) x) = ∑ y, D.arrive (D.reach k) y := by
  simp only [row, arrive, Finset.sum_mul]
  exact Finset.sum_comm

theorem balance (k : ℕ) :
    D.gap - D.lostRow - D.lostCol ≤
      D.sent (k + 1) + D.store (D.reach (k + 1)) - D.store (D.reach k) := by
  have r := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ D.row_step k x)
  have c := Finset.sum_le_sum (s := Finset.univ) (fun y _ ↦ D.col_step k y)
  unfold input at r
  rw [Finset.sum_add_distrib, D.store_eq, Finset.sum_add_distrib, D.arrive_eq] at r
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at c
  unfold gap lostRow lostCol sent store
  unfold store at r
  simp only [Finset.sum_sub_distrib] at r c ⊢
  linarith

theorem alternating (k : ℕ) :
    (k : ℝ) * (D.gap - D.lostRow - D.lostCol - D.sent k) ≤ ∑ y, col D.N y := by
  have h : (k : ℝ) * (D.gap - D.lostRow - D.lostCol - D.sent k) ≤ D.store (D.reach k) := by
    induction k with
    | zero => simp [store, reach]
    | succ k ih =>
      have hs : D.sent k ≤ D.sent (k + 1) :=
        Finset.sum_le_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (D.reach_mono k y) (D.t0 y))
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) k), D.balance k]
  exact le_trans h (Finset.sum_le_sum (fun y _ ↦
    mul_le_of_le_one_right (Finset.sum_nonneg (fun x _ ↦ D.n0 x y)) (D.reach_le k y)))

structure Reverse (E : Network R C) : Prop where
  pos : E.P = D.N
  neg : E.N = D.P

variable {D} {E : Network R C}

theorem Reverse.symm (h : D.Reverse E) : E.Reverse D := ⟨h.neg.symm, h.pos.symm⟩

theorem Reverse.rows (h : D.Reverse E) (x : R) : E.dr x = D.dr x := by
  rw [dr, dr, h.pos, h.neg, max_comm]

theorem Reverse.cols (h : D.Reverse E) (y : C) : E.dc y = D.dc y := by
  rw [dc, dc, h.pos, h.neg, max_comm]

variable (D E)

def cross (k : ℕ) := ∑ x, E.s x * D.active (D.reach k) x

def contact (k j : ℕ) := ∑ y, D.dc y * D.reach k y * E.reach j y

private theorem scale_eq {a d : ℝ} (h : 0 ≤ a) (h' : a ≤ d) : d * (a / d) = a := by
  rcases (h.trans h').eq_or_lt with hd | hd
  · have ha : a = 0 := le_antisymm (h'.trans hd.ge) h
    simp [ha]
  · exact mul_div_cancel₀ a hd.ne'

theorem step_eq (k : ℕ) (y : C) :
    D.dc y * D.reach (k + 1) y = D.arrive (D.reach k) y :=
  scale_eq (Finset.sum_nonneg (fun x _ ↦
    mul_nonneg (D.p0 x y) (D.active_nonneg (D.reach_nonneg k) x))) (D.arrive_le (D.reach_le k) y)

theorem active_eq (k : ℕ) (x : R) :
    D.dr x * D.active (D.reach k) x = D.input (D.reach k) x :=
  scale_eq (add_nonneg (D.s0 x) (Finset.sum_nonneg (fun y _ ↦
    mul_nonneg (D.n0 x y) (D.reach_nonneg k y)))) (D.input_le (D.reach_le k) x)

variable {D E}

private theorem Reverse.expand (h : D.Reverse E) (k j : ℕ) :
    (∑ x, D.input (D.reach k) x * E.active (E.reach j) x) =
      E.cross D j + D.contact E k (j + 1) := by
  simp only [input, add_mul, Finset.sum_add_distrib, Finset.sum_mul, cross, contact]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_right_comm, ← h.cols, E.step_eq, arrive, h.pos, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun x _ ↦ mul_right_comm _ _ _)

theorem Reverse.exchange (h : D.Reverse E) (k j : ℕ) :
    D.contact E (k + 1) j + D.cross E k = D.contact E k (j + 1) + E.cross D j := by
  have hswap : D.contact E (k + 1) j = E.contact D j (k + 1) :=
    Finset.sum_congr rfl (fun y _ ↦ by rw [h.cols, mul_right_comm])
  rw [hswap, add_comm, ← h.symm.expand, add_comm, ← h.expand]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← D.active_eq, ← E.active_eq, h.rows, mul_right_comm]

theorem Reverse.reciprocity (h : D.Reverse E) (k : ℕ) : D.cross E k = E.cross D k := by
  have hsum (u v : ℕ) :
      D.contact E u v + (∑ i ∈ Finset.range u, D.cross E i) +
        (∑ i ∈ Finset.range v, E.cross D i) = ∑ i ∈ Finset.range (v + u), E.cross D i := by
    induction u generalizing v with
    | zero => simp [contact, reach]
    | succ u ih =>
      have hh := ih (v + 1)
      rw [Finset.sum_range_succ, Nat.add_right_comm v 1 u] at hh
      rw [Finset.sum_range_succ, ← Nat.add_assoc]
      linarith [h.exchange u v]
  have eq (u : ℕ) :
      (∑ i ∈ Finset.range u, D.cross E i) = ∑ i ∈ Finset.range u, E.cross D i := by
    simpa [contact, reach] using hsum u 0
  have h' := eq (k + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, eq] at h'
  exact add_left_cancel h'

variable (D)

def rowSink (k : ℕ) := ∑ x, (D.dr x - row D.P x) * D.active (D.reach k) x

def colSink (k : ℕ) := ∑ y, (D.dc y - col D.N y) * D.reach k y

def tail (k : ℕ) := (∑ x, D.s x) - D.rowSink k - D.colSink (k + 1)

theorem tail_eq (k : ℕ) :
    D.tail k = D.store (D.reach (k + 1)) - D.store (D.reach k) := by
  have r (x : R) : D.input (D.reach k) x =
      row D.P x * D.active (D.reach k) x + (D.dr x - row D.P x) * D.active (D.reach k) x := by
    rw [← D.active_eq, sub_mul]
    linarith
  have c (y : C) : D.arrive (D.reach k) y =
      col D.N y * D.reach (k + 1) y + (D.dc y - col D.N y) * D.reach (k + 1) y := by
    rw [← D.step_eq, sub_mul]
    linarith
  have r' := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ ↦ r x)
  have c' := Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ ↦ c y)
  unfold input at r'
  rw [Finset.sum_add_distrib, D.store_eq, Finset.sum_add_distrib, D.arrive_eq, c',
    Finset.sum_add_distrib] at r'
  unfold tail store rowSink colSink
  unfold store at r'
  linarith

theorem tail_nonneg (k : ℕ) : 0 ≤ D.tail k := by
  rw [D.tail_eq]
  exact sub_nonneg.mpr (Finset.sum_le_sum (fun y _ ↦
    mul_le_mul_of_nonneg_left (D.reach_mono k y) (Finset.sum_nonneg (fun x _ ↦ D.n0 x y))))

theorem tail_le (k : ℕ) : D.tail (k + 1) ≤ D.tail k := by
  have hc : D.colSink (k + 1 + 1) ≥ D.colSink (k + 1) :=
    Finset.sum_le_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (D.reach_mono (k + 1) y)
      (sub_nonneg.mpr (le_max_right _ _)))
  have hr : D.rowSink (k + 1) ≥ D.rowSink k := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (le_max_left _ _))
    apply div_le_div_of_nonneg_right _ (D.dr_nonneg x)
    exact add_le_add_right (Finset.sum_le_sum (fun y _ ↦
      mul_le_mul_of_nonneg_left (D.reach_mono k y) (D.n0 x y))) _
  exact sub_le_sub (sub_le_sub_left hr _) hc

theorem tail_bound (k : ℕ) :
    ((k : ℝ) + 1) * D.tail k ≤ ∑ y, col D.N y := by
  have h : ((k : ℝ) + 1) * D.tail k ≤ D.store (D.reach (k + 1)) := by
    induction k with
    | zero => simp [tail_eq, store, reach]
    | succ k ih =>
      rw [Nat.cast_succ]
      have hk := add_nonneg (Nat.cast_nonneg (α := ℝ) k) zero_le_one
      linarith [mul_le_mul_of_nonneg_left (D.tail_le k) hk, D.tail_eq (k + 1)]
  exact le_trans h (Finset.sum_le_sum (fun y _ ↦
    mul_le_of_le_one_right (Finset.sum_nonneg (fun x _ ↦ D.n0 x y)) (D.reach_le (k + 1) y)))

private theorem squeeze {ι : Type} [Fintype ι] (f g a : ι → ℝ)
    (h : ∀ i, f i ≤ g i) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    (∑ i, f i * a i) ≤ ∑ i, g i * a i ∧
    (∑ i, g i * a i) ≤ (∑ i, f i * a i) + ∑ i, (g i - f i) := by
  constructor
  · exact Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (h0 i))
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr (h i)) (h1 i)]

theorem col_bounds (k : ℕ) :
    D.sent k ≤ D.colSink k ∧ D.colSink k ≤ D.sent k + D.lostCol :=
  squeeze D.t (fun y ↦ D.dc y - col D.N y) (D.reach k) D.t1
    (D.reach_nonneg k) (D.reach_le k)

variable {D}

theorem Reverse.row_bounds (h : D.Reverse E) (k : ℕ) :
    D.cross E k ≤ D.rowSink k ∧ D.rowSink k ≤ D.cross E k + E.lostRow := by
  have h' := squeeze E.s (fun x ↦ E.dr x - row E.N x) (D.active (D.reach k)) E.s1
    (D.active_nonneg (D.reach_nonneg k)) (D.active_le (D.reach_le k))
  unfold cross rowSink lostRow
  unfold dr at h' ⊢
  simp only [h.neg, h.pos, max_comm (row D.N _) (row D.P _)] at h' ⊢
  exact h'

theorem Reverse.supply (h : D.Reverse E) :
    D.gap - D.lostRow + E.lostRow = (∑ x, D.s x) - ∑ x, E.s x := by
  unfold gap lostRow
  simp only [h.rows, h.neg, Finset.sum_sub_distrib]
  linarith

theorem Reverse.signed (h : D.Reverse E) (k : ℕ) :
    ((k : ℝ) + 1) *
      (D.gap - D.lostRow - D.lostCol - (D.sent (k + 1) - E.sent (k + 1))) ≤
        ∑ y, col D.N y := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_
    (add_nonneg (Nat.cast_nonneg (α := ℝ) k) zero_le_one)) (D.tail_bound k)
  have he := E.tail_nonneg k
  unfold tail at he ⊢
  linarith [h.supply, (h.row_bounds k).2, (D.col_bounds (k + 1)).2,
    (h.symm.row_bounds k).1, (E.col_bounds (k + 1)).1, h.reciprocity k]

variable (D)

def clip (u : R → ℝ) (v : C → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    Network R C where
  P := D.P
  N := D.N
  p0 := D.p0
  n0 := D.n0
  s x := min (D.dr x - row D.N x) (u x)
  t y := min (D.dc y - col D.N y) (v y)
  s0 x := le_min (sub_nonneg.mpr (le_max_right _ _)) (hu x)
  t0 y := le_min (sub_nonneg.mpr (le_max_right _ _)) (hv y)
  s1 _ := min_le_left _ _
  t1 _ := min_le_left _ _

private theorem spill {p n u a : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (h : p - n ≤ u + a) :
    max p n - n - min (max p n - n) u ≤ a := by
  apply sub_le_iff_le_add.mpr
  rw [add_min]
  refine le_min (by linarith) ?_
  exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))

theorem clip_row {u : R → ℝ} {v : C → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    {a : R → ℝ} (ha : ∀ x, 0 ≤ a x) (h : ∀ x, row D.P x - row D.N x ≤ u x + a x) :
    (D.clip u v hu hv).lostRow ≤ ∑ x, a x :=
  Finset.sum_le_sum (fun x _ ↦ spill (hu x) (ha x) (h x))

theorem clip_col {u : R → ℝ} {v : C → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    {b : C → ℝ} (hb : ∀ y, 0 ≤ b y) (h : ∀ y, col D.P y - col D.N y ≤ v y + b y) :
    (D.clip u v hu hv).lostCol ≤ ∑ y, b y :=
  Finset.sum_le_sum (fun y _ ↦ spill (hv y) (hb y) (h y))

end Network

structure Joint (μ : R → ℝ) (ν : C → ℝ) where
  w : R → C → ℝ
  nonneg : ∀ x y, 0 ≤ w x y
  left : ∀ x, row w x = μ x
  right : ∀ y, col w y = ν y

namespace Joint

variable {μ : R → ℝ} {ν : C → ℝ} (J : Joint μ ν)

theorem left_avg (f : R → ℝ) :
    (∑ x, ∑ y, J.w x y * f x) = ∑ x, μ x * f x := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_mul, ← J.left x, row]

theorem right_avg (g : C → ℝ) :
    (∑ x, ∑ y, J.w x y * g y) = ∑ y, ν y * g y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_mul, ← J.right y, col]

theorem one_sided (f : R → ℝ) (g : C → ℝ) :
    (∑ x, μ x * f x) ≤
      (∑ x, ∑ y, J.w x y * max (f x - g y) 0) + ∑ y, ν y * g y := by
  rw [← J.left_avg f, ← J.right_avg g, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (le_max_left _ _)) (J.nonneg x y)

end Joint

structure Crossing (μ : R → ℝ) (ν : C → ℝ) where
  rows : Joint μ μ
  cols : Joint ν ν
  cells : Joint (fun x : R × R ↦ rows.w x.1 x.2) (fun y : C × C ↦ cols.w y.1 y.2)
  rowFirst : ∀ x (g : C → ℝ),
    (∑ y, cells.w x y * g y.1) = rows.w x.1 x.2 * ∑ z, ν z * g z
  rowLast : ∀ x (g : C → ℝ),
    (∑ y, cells.w x y * g y.2) = rows.w x.1 x.2 * ∑ z, ν z * g z
  colFirst : ∀ y (f : R → ℝ),
    (∑ x, cells.w x y * f x.1) = cols.w y.1 y.2 * ∑ z, μ z * f z
  colLast : ∀ y (f : R → ℝ),
    (∑ x, cells.w x y * f x.2) = cols.w y.1 y.2 * ∑ z, μ z * f z

namespace Crossing

variable {μ : R → ℝ} {ν : C → ℝ} (J : Crossing μ ν)
  (A B C' D : R → C → ℝ)

def table (x : R × R) (y : C × C) :=
  J.cells.w x y * (A x.1 y.1 - B x.1 y.2 - (C' x.2 y.1 - D x.2 y.2))

theorem row_projection (x : R × R) :
    row (J.table A B C' D) x =
      J.rows.w x.1 x.2 * ((∑ y, ν y * (A x.1 y - B x.1 y)) -
        ∑ y, ν y * (C' x.2 y - D x.2 y)) := by
  simp only [row, table, mul_sub, Finset.sum_sub_distrib]
  rw [J.rowFirst x (A x.1), J.rowLast x (B x.1), J.rowFirst x (C' x.2), J.rowLast x (D x.2)]

theorem col_projection (y : C × C) :
    col (J.table A B C' D) y =
      J.cols.w y.1 y.2 * ((∑ x, μ x * (A x y.1 - C' x y.1)) -
        ∑ x, μ x * (B x y.2 - D x y.2)) := by
  simp only [col, table, mul_sub, Finset.sum_sub_distrib]
  rw [J.colFirst y (fun x ↦ A x y.1), J.colFirst y (fun x ↦ B x y.2),
    J.colLast y (fun x ↦ C' x y.1), J.colLast y (fun x ↦ D x y.2)]
  linarith

theorem total :
    (∑ x, row (J.table A B C' D) x) =
      (∑ x, μ x * ∑ y, ν y * (A x y - B x y)) -
        ∑ x, μ x * ∑ y, ν y * (C' x y - D x y) := by
  simp only [J.row_projection, Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib]
  rw [J.rows.left_avg, J.rows.left_avg, J.rows.right_avg, J.rows.right_avg]

end Crossing

end

end BeeKEMResearch.Coupling

#print axioms BeeKEMResearch.Coupling.Network.alternating
#print axioms BeeKEMResearch.Coupling.Network.Reverse.signed
#print axioms BeeKEMResearch.Coupling.Joint.one_sided
#print axioms BeeKEMResearch.Coupling.Crossing.total
#print axioms BeeKEMResearch.Coupling.Crossing.col_projection

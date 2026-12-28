import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.FreshProbability

open scoped BigOperators

noncomputable section

variable {E B : Type} [Fintype E] [Fintype B] {S : B → Type}

def debt (d : ∀ b, S b → E → ℝ) (x : ∀ b, S b) (e : E) : ℝ :=
  ∑ b, d b (x b) e

def reward (g : ∀ b, S b → ℝ) (x : ∀ b, S b) : ℝ :=
  ∑ b, g b (x b)

def dot (p q : E → ℝ) : ℝ := ∑ e, p e * q e

def energy (p : E → ℝ) : ℝ := ∑ e, p e ^ 2

def history (D : ℕ → E → ℝ) (t : ℕ) (e : E) : ℝ :=
  ∑ r ∈ Finset.range t, D r e

theorem penalty (d : ∀ b, S b → E → ℝ) (x : ∀ b, S b) (p : E → ℝ) :
    dot p (debt d x) = ∑ b, dot p (d b (x b)) := by
  unfold dot debt
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem local_bound (d : ∀ b, S b → E → ℝ) (g : ∀ b, S b → ℝ)
    (x y : ∀ b, S b) (p : E → ℝ) (η : ℝ)
    (consistent : ∀ e, debt d y e = 0)
    (best : ∀ b s, g b s - η * dot p (d b s) ≤
      g b (x b) - η * dot p (d b (x b))) :
    reward g y ≤ reward g x - η * dot p (debt d x) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun b _ ↦ best b (y b)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← penalty] at h
  have zero : dot p (debt d y) = 0 := by simp [dot, consistent]
  rw [zero, mul_zero, sub_zero] at h
  exact h

theorem energy_step (D : ℕ → E → ℝ) (t : ℕ) :
    energy (history D (t+1)) - energy (history D t) =
      2 * dot (history D t) (D t) + energy (D t) := by
  unfold energy dot
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [history, Finset.sum_range_succ]
  ring

theorem energy_sum (D : ℕ → E → ℝ) (T : ℕ) :
    energy (history D T) =
      2 * (∑ t ∈ Finset.range T, dot (history D t) (D t)) +
      ∑ t ∈ Finset.range T, energy (D t) := by
  have h := Finset.sum_range_sub (fun t ↦ energy (history D t)) T
  simp only [energy_step, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have zero : energy (history D 0) = 0 := by simp [energy, history]
  rw [zero, sub_zero] at h
  exact h.symm

theorem total_energy_bound (D : ℕ → E → ℝ) (T : ℕ)
    (unit : ∀ t < T, ∀ e, (D t e)^2 ≤ 1) :
    ∑ t ∈ Finset.range T, energy (D t) ≤ (T : ℝ) * Fintype.card E := by
  have h : ∑ t ∈ Finset.range T, energy (D t) ≤
      ∑ _t ∈ Finset.range T, ∑ _e : E, (1 : ℝ) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    exact Finset.sum_le_sum fun e _ ↦ unit t (Finset.mem_range.mp ht) e
  simpa using h

theorem certificate (d : ∀ b, S b → E → ℝ) (g : ∀ b, S b → ℝ)
    (x : ℕ → ∀ b, S b) (y : ∀ b, S b) (η : ℝ) (T : ℕ)
    (nonneg : 0 ≤ η)
    (consistent : ∀ e, debt d y e = 0)
    (unit : ∀ t < T, ∀ e, (debt d (x t) e)^2 ≤ 1)
    (best : ∀ t < T, ∀ b s,
      g b s - η * dot (history (fun r ↦ debt d (x r)) t) (d b s) ≤
      g b (x t b) - η * dot (history (fun r ↦ debt d (x r)) t) (d b (x t b))) :
    (T : ℝ) * reward g y + (η/2) * energy (history (fun r ↦ debt d (x r)) T) ≤
      (∑ t ∈ Finset.range T, reward g (x t)) +
        (η/2) * ((T : ℝ) * Fintype.card E) := by
  let D := fun r ↦ debt d (x r)
  have h : (∑ _t ∈ Finset.range T, reward g y) ≤
      ∑ t ∈ Finset.range T, (reward g (x t) - η * dot (history D t) (D t)) :=
    Finset.sum_le_sum fun t ht ↦
      local_bound d g (x t) y (history D t) η consistent (best t (Finset.mem_range.mp ht))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at h
  change (T : ℝ) * reward g y + (η/2) * energy (history D T) ≤ _
  rw [energy_sum]
  have k := mul_le_mul_of_nonneg_left (total_energy_bound D T unit) nonneg
  linarith

section LocalTables

variable [∀ b, Fintype (S b)] [∀ b, Nonempty (S b)]
variable (d : ∀ b, S b → E → ℝ) (g : ∀ b, S b → ℝ) (η : ℝ)

def winners (p : E → ℝ) (b : B) : Finset (Fin (Fintype.card (S b))) :=
  Finset.univ.filter fun i ↦
    let t := (Fintype.equivFin (S b)).symm i
    ∀ s, g b s - η * dot p (d b s) ≤ g b t - η * dot p (d b t)

omit [Fintype B] in
theorem winners_nonempty (p : E → ℝ) (b : B) :
    (winners d g η p b).Nonempty := by
  obtain ⟨t, _, h⟩ := Finset.exists_max_image Finset.univ
    (fun s ↦ g b s - η * dot p (d b s)) Finset.univ_nonempty
  refine ⟨Fintype.equivFin (S b) t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp only [Equiv.symm_apply_apply]
  exact fun s ↦ h s (Finset.mem_univ _)

def chooseBlock (p : E → ℝ) (b : B) : S b :=
  (Fintype.equivFin (S b)).symm ((winners d g η p b).min' (winners_nonempty d g η p b))

omit [Fintype B] in
theorem chooseBlock_max (p : E → ℝ) (b : B) (s : S b) :
    g b s - η * dot p (d b s) ≤
      g b (chooseBlock d g η p b) - η * dot p (d b (chooseBlock d g η p b)) := by
  have h := Finset.min'_mem (winners d g η p b) (winners_nonempty d g η p b)
  exact (Finset.mem_filter.mp h).2 s

def account : ℕ → E → ℝ
  | 0 => fun _ ↦ 0
  | t+1 =>
    let p := account t
    fun e ↦ p e + debt d (chooseBlock d g η p) e

def states (t : ℕ) : ∀ b, S b := chooseBlock d g η (account d g η t)

theorem accumulated (t : ℕ) :
    history (fun r ↦ debt d (states d g η r)) t = account d g η t := by
  induction t with
  | zero => funext e; simp [history, account]
  | succ t ih =>
    funext e
    have h := congrFun ih e
    unfold history at h ⊢
    rw [Finset.sum_range_succ, h, account]
    rfl

def total (T : ℕ) : ℝ := ∑ t ∈ Finset.range T, reward g (states d g η t)

theorem one_sided (T : ℕ) (nonneg : 0 ≤ η)
    (unit : ∀ (x : ∀ b, S b) e, (debt d x e)^2 ≤ 1)
    (y : ∀ b, S b) (consistent : ∀ e, debt d y e = 0) :
    (T : ℝ) * reward g y ≤ total d g η T + (η/2) * ((T : ℝ) * Fintype.card E) := by
  have h := certificate d g (states d g η) y η T nonneg consistent
    (fun t _ ↦ unit (states d g η t)) (by
      intro t _ b s
      rw [accumulated]
      exact chooseBlock_max d g η _ b s)
  refine le_trans (le_add_of_nonneg_right ?_) h
  exact mul_nonneg (div_nonneg nonneg zero_le_two) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

def upper (T : ℕ) : ℝ :=
  max (total d g η T) (total d (fun b s ↦ -g b s) η T) +
    (η/2) * ((T : ℝ) * Fintype.card E)

theorem both_sides (T : ℕ) (nonneg : 0 ≤ η)
    (unit : ∀ (x : ∀ b, S b) e, (debt d x e)^2 ≤ 1)
    (y : ∀ b, S b) (consistent : ∀ e, debt d y e = 0) :
    (T : ℝ) * |reward g y| ≤ upper d g η T := by
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T), ← abs_mul, abs_le]
  have h := one_sided d g η T nonneg unit y consistent
  have k := one_sided d (fun b s ↦ -g b s) η T nonneg unit y consistent
  have neg : reward (fun b s ↦ -g b s) y = -reward g y := by
    simp only [reward, Finset.sum_neg_distrib]
  rw [neg, mul_neg] at k
  unfold upper
  constructor
  · exact neg_le.mp (k.trans (add_le_add_left (le_max_right _ _) _))
  exact h.trans (add_le_add_left (le_max_left _ _) _)

end LocalTables

section EqualityEdges

variable {Q : Type} [DecidableEq B] [DecidableEq Q]
    (l r : E → B) (a b : E → ∀ v : B, S v → Q)

def incidence (v : B) (s : S v) (e : E × Q) : ℝ :=
  (if v = l e.1 then (if a e.1 v s = e.2 then 1 else 0) else 0) -
  (if v = r e.1 then (if b e.1 v s = e.2 then 1 else 0) else 0)

omit [Fintype E] in
theorem differences (x : ∀ v, S v) (e : E × Q) :
    debt (incidence l r a b) x e =
    (if a e.1 (l e.1) (x (l e.1)) = e.2 then (1 : ℝ) else 0) -
    (if b e.1 (r e.1) (x (r e.1)) = e.2 then 1 else 0) := by
  simp [debt, incidence, Finset.sum_sub_distrib]

omit [Fintype E] in
theorem bounded (x : ∀ v, S v) (e : E × Q) :
    (debt (incidence l r a b) x e)^2 ≤ 1 := by
  rw [differences]
  split_ifs <;> norm_num

variable [Fintype Q] [∀ v, Fintype (S v)] [∀ v, Nonempty (S v)]

theorem table_upper (g : ∀ v, S v → ℝ) (η : ℝ) (T : ℕ) (nonneg : 0 ≤ η)
    (y : ∀ v, S v) (same : ∀ e, a e (l e) (y (l e)) = b e (r e) (y (r e))) :
    (T : ℝ) * |reward g y| ≤ upper (incidence l r a b) g η T := by
  apply both_sides _ _ _ _ nonneg (bounded l r a b)
  intro e
  rw [differences, same, sub_self]

end EqualityEdges

theorem imbalance (L M N η R T : ℝ)
    (h : T * L + (η/2) * R ≤ M + (η/2) * (T * N))
    (low : -1 ≤ L) (high : M ≤ T) (pos : 0 ≤ T) :
    η * R ≤ (4 + η * N) * T := by
  linarith [mul_le_mul_of_nonneg_left low pos]

abbrev Quad := Bool → Bool → ℝ

def contrast (z : Quad) : ℝ :=
  z false false - z false true - z true false + z true true

theorem flip (z : Quad) (b : Bool) :
    (if b then (-1 : ℝ) else 1) *
      contrast (fun i j ↦ z (if b then !i else i) j) = contrast z := by
  cases b <;> simp [contrast]
  ring

theorem mixed (z w r : Quad) (u v : Bool → ℝ)
    (h : ∀ i j, z i j - w i j = u i + v j + r i j) :
    contrast z = contrast w + contrast r := by
  unfold contrast
  linarith [h false false, h false true, h true false, h true true]

variable {I U : Type} [Fintype I] [Fintype U]

def batch (c : I → ℝ) (z : I → U → Quad) : ℝ :=
  ∑ t, ∑ i, c i * contrast (z i t)

theorem permute (c : I → ℝ) (z : I → U → Quad) (π : I → U ≃ U) :
    batch c (fun i t ↦ z i (π i t)) = batch c z := by
  unfold batch
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := U))
    (t := Finset.univ (α := I)) (f := fun t i ↦ c i * contrast (z i t))]
  exact Finset.sum_congr rfl fun i _ ↦ (π i).sum_comp fun t ↦ c i * contrast (z i t)

theorem repaired (c : I → ℝ) (z w r : I → U → Quad) (π : I → U ≃ U)
    (u v : I → U → Bool → ℝ)
    (h : ∀ i t a b, z i (π i t) a b - w i t a b =
      u i t a + v i t b + r i t a b) :
    batch c z = batch c w + batch c r := by
  rw [← permute c z π]
  unfold batch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mixed _ _ _ _ _ (h i t), mul_add]

theorem recompute_bound (c : I → ℝ) (z w r : I → U → Quad) (π : I → U ≃ U)
    (u v : I → U → Bool → ℝ)
    (h : ∀ i t a b, z i (π i t) a b - w i t a b =
      u i t a + v i t b + r i t a b)
    (A M R : ℝ)
    (consistent : A + R ≤ batch c z)
    (replay : ∀ t, ∑ i, c i * contrast (w i t) ≤ M) :
    A + R ≤ (Fintype.card U : ℝ) * M + batch c r := by
  rw [repaired c z w r π u v h] at consistent
  have bound : batch c w ≤ ∑ _t : U, M :=
    Finset.sum_le_sum fun t _ ↦ replay t
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
  linarith

end

end BeeKEM.Research.FreshProbability

#print axioms BeeKEM.Research.FreshProbability.certificate
#print axioms BeeKEM.Research.FreshProbability.imbalance
#print axioms BeeKEM.Research.FreshProbability.flip
#print axioms BeeKEM.Research.FreshProbability.recompute_bound
#print axioms BeeKEM.Research.FreshProbability.both_sides
#print axioms BeeKEM.Research.FreshProbability.table_upper

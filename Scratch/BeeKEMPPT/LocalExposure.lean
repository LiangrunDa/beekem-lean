import Mathlib.Data.Finset.Lattice.Fold

namespace BeeKEM.LocalExposure

def left (t j : ℕ) := if j ≤ t then j else 0
def right (N t j : ℕ) := if t < j then N + 1 - j else 0
def code (N t : ℕ) (S : Finset ℕ) : ℕ × ℕ :=
  (S.sup (left t), S.sup (right N t))

def keep (q r : ℕ) := if q ≤ r then r else 0

theorem sup_cut (S : Finset ℕ) (f : ℕ → ℕ) (B : ℕ → Prop) [DecidablePred B]
    (q : ℕ) (compat : ∀ x, 0 < f x → (B x ↔ q ≤ f x)) :
    (S.filter B).sup f = keep q (S.sup f) := by
  unfold keep
  split
  next h =>
    apply le_antisymm
    · exact Finset.sup_le fun j hj => Finset.le_sup (Finset.mem_filter.mp hj).1
    · by_cases pos : 0 < S.sup f
      · obtain ⟨j,hj,large⟩ := (Finset.le_sup_iff (s := S) (f := f) pos).mp le_rfl
        have yes := (compat j (lt_of_lt_of_le pos large)).mpr (h.trans large)
        exact Finset.le_sup_of_le (Finset.mem_filter.mpr ⟨hj,yes⟩) large
      · omega
  next h =>
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro j hj
    obtain ⟨mem,yes⟩ := Finset.mem_filter.mp hj
    by_contra! pos
    exact h (((compat j pos).mp yes).trans (Finset.le_sup mem))

def recover (N a b t : ℕ) (D : Finset ℕ) (g : ℕ × ℕ) : ℕ × ℕ :=
  (max (code N t D).1 (keep (a+1) g.1), max (code N t D).2 (keep (N+1-b) g.2))

theorem recover_eq {N a b t : ℕ} (atLeft : a ≤ t) (atRight : t ≤ b)
    (D S : Finset ℕ) :
    code N t (D ∪ S.filter (fun j => a < j ∧ j ≤ b)) =
      recover N a b t D (code N t S) := by
  have l := sup_cut S (left t) (fun j => a < j ∧ j ≤ b) (a+1) (by
    intro j
    unfold left
    split <;> omega)
  have r := sup_cut S (right N t) (fun j => a < j ∧ j ≤ b) (N+1-b) (by
    intro j
    unfold right
    split <;> omega)
  unfold recover code
  rw [Finset.sup_union, Finset.sup_union, l, r]

theorem unchanged (N t : ℕ) {S : Finset ℕ} (no : t+1 ∉ S) :
    code N t S = code N (t+1) S := by
  apply Prod.ext
  · change S.sup (left t) = S.sup (left (t+1))
    apply Finset.sup_congr rfl
    intro j hj
    have : j ≠ t+1 := fun eq => no (eq ▸ hj)
    unfold left
    split_ifs <;> omega
  · change S.sup (right N t) = S.sup (right N (t+1))
    apply Finset.sup_congr rfl
    intro j hj
    have : j ≠ t+1 := fun eq => no (eq ▸ hj)
    unfold right
    split_ifs <;> omega

theorem read_left (N t : ℕ) (S : Finset ℕ) :
    (code N (t+1) S).1 ≥ t+1 ↔ t+1 ∈ S := by
  change t+1 ≤ S.sup (left (t+1)) ↔ _
  rw [Finset.le_sup_iff (Nat.zero_lt_succ t)]
  constructor
  · rintro ⟨j,hj,le⟩
    have : j = t+1 := by unfold left at le; split at le <;> omega
    exact this ▸ hj
  · exact fun h => ⟨t+1,h,by simp [left]⟩

theorem read_right {N t : ℕ} (inside : t < N) (S : Finset ℕ) :
    (code N t S).2 ≥ N-t ↔ t+1 ∈ S := by
  change N-t ≤ S.sup (right N t) ↔ _
  rw [Finset.le_sup_iff (Nat.sub_pos_of_lt inside)]
  constructor
  · rintro ⟨j,hj,le⟩
    have : j = t+1 := by unfold right at le; split at le <;> omega
    exact this ▸ hj
  · exact fun h => ⟨t+1,h,by unfold right; split <;> omega⟩

def flip (t j : ℕ) := 2*t+1-j

def InBlock (N t : ℕ) (S : Finset ℕ) : Prop :=
  ∀ j ∈ S, 0 < j ∧ j ≤ t ∧ flip t j ≤ N

theorem sup_left_le {N t : ℕ} {S T : Finset ℕ}
    (hS : InBlock N t S) (hT : InBlock N t T) :
    S.sup (left t) ≤ T.sup (left t) ↔ ∀ x ∈ S, ∃ y ∈ T, x ≤ y := by
  rw [Finset.sup_le_iff]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  obtain ⟨pos,bnd,_⟩ := hS x hx
  rw [show left t x = x from ite_eq_left bnd, Finset.le_sup_iff pos]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  rw [show left t y = y from ite_eq_left (hT y hy).2.1]

theorem sup_right_le {N t : ℕ} {S T : Finset ℕ}
    (hS : InBlock N t S) (hT : InBlock N t T) :
    (S.image (flip t)).sup (right N t) ≤ (T.image (flip t)).sup (right N t) ↔
      ∀ x ∈ S, ∃ y ∈ T, x ≤ y := by
  rw [Finset.sup_image, Finset.sup_image, Finset.sup_le_iff]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  obtain ⟨pos,bnd,room⟩ := hS x hx
  have enough : 0 < right N t (flip t x) := by
    unfold right
    unfold flip at *
    split <;> omega
  simp only [Function.comp_apply]
  rw [Finset.le_sup_iff enough]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  simp only [Function.comp_apply]
  obtain ⟨py,by',ry⟩ := hT y hy
  unfold right
  unfold flip at *
  split_ifs <;> omega

theorem end_faces {N t : ℕ} {S : Finset ℕ} (hS : InBlock N t S) :
    S.sup (right N t) = 0 ∧ (S.image (flip t)).sup (left t) = 0 := by
  constructor
  · apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro x hx
    simp [right, not_lt.mpr (hS x hx).2.1]
  · apply Nat.eq_zero_of_le_zero
    rw [Finset.sup_image]
    apply Finset.sup_le
    intro x hx
    have le := (hS x hx).2.1
    simp only [Function.comp_apply]
    unfold left flip
    split <;> omega

theorem mirror_partition {N t : ℕ} {S T : Finset ℕ}
    (hS : InBlock N t S) (hT : InBlock N t T) :
    code N t S = code N t T ↔
    code N t (S.image (flip t)) = code N t (T.image (flip t)) := by
  simp only [code, Prod.mk.injEq, (end_faces hS).1, (end_faces hT).1,
    (end_faces hS).2, (end_faces hT).2, and_true, true_and]
  rw [le_antisymm_iff, sup_left_le hS hT, sup_left_le hT hS,
    le_antisymm_iff, sup_right_le hS hT, sup_right_le hT hS]
end BeeKEM.LocalExposure

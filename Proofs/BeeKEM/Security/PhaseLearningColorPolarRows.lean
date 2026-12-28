module

public import Proofs.BeeKEM.Security.PhaseLearningColorPolarMass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar

namespace Board

variable {α : Type} {n : Nat} (D : Board α n) (xs : List α)

def initial (v : Fin n → Nat) (i : Fin n) := if v i = 0 then 1 else 0

def update (t : Nat) (v : Fin n → Nat) (i : Fin n) : Nat :=
  if 0 < D.play (initial v) xs i then t+1 else v i

def rows : Nat → Fin n → Nat
  | 0 => fun _ ↦ 0
  | t+1 => D.update xs t (rows t)

theorem rows_le (t : Nat) (i : Fin n) : D.rows xs t i ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [rows,update]
    split <;> omega

theorem consistent {i j : Fin n} {c : α} (mem : c ∈ xs)
    (li : D.uses c i = true) (rj : D.uses c j = true)
    (t : Nat) (pos : 0 < D.rows xs t i) (same : D.rows xs t i = D.rows xs t j) :
    D.wants c i = D.wants c j := by
  induction t with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | succ t ih =>
    have li' := D.rows_le xs t i
    have rj' := D.rows_le xs t j
    simp only [rows,update] at same pos
    split at same <;> split at same
    · exact D.agree _ mem (by assumption) (by assumption) li rj
    · omega
    · omega
    exact ih (by split at pos <;> omega) same

def remaining (t : Nat) := mass (initial (D.rows xs t))

theorem start : D.remaining xs 0 = n := by simp [remaining,initial,rows,mass]

variable {s : Nat} (small : ∀ i, D.count i xs ≤ s)

include small in
theorem reduce (t : Nat) :
    D.remaining xs t + 2^s * D.remaining xs (t+1) ≤ 2^s * D.remaining xs t := by
  let v := D.rows xs t
  have bound (i : Fin n) : D.play (initial v) xs i + 2^s * initial (D.update xs t v) i ≤
      2^s * initial v i := by
    by_cases h : 0 < D.play (initial v) xs i
    · have cap := (D.play_bound (initial v) i xs).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (small i)))
      have zero : initial (D.update xs t v) i = 0 := by simp [initial,update,h]
      simpa only [zero,Nat.mul_zero,Nat.add_zero] using cap
    have eq : initial (D.update xs t v) i = initial v i := by simp [initial,update,h]
    rw [Nat.eq_zero_of_le_zero (not_lt.mp h),eq,Nat.zero_add]
  apply le_trans (Nat.add_le_add_right (D.mass_play (initial v) xs) _)
  unfold remaining mass
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ bound i

theorem shrink {f : Nat → Nat} {K : Nat} (pos : 0 < K)
    (step : ∀ t, f t + K * f (t+1) ≤ K * f t) (t : Nat) :
    2 * f (t+K) ≤ f t := by
  have bound (r : Nat) : r * f (t+r) + K * f (t+r) ≤ K * f t := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h := step (t+r)
      have le : f (t+r+1) ≤ f (t+r) :=
        Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans h) pos
      have le' := Nat.mul_le_mul_left r le
      rw [Nat.succ_mul]
      change r * f (t+r+1) + f (t+r+1) + K * f (t+r+1) ≤ K * f t
      omega
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [two_mul,Nat.mul_add]
  exact bound K

include small in
theorem left_bound (r : Nat) : 2^r * D.remaining xs (2^s * r) ≤ n := by
  induction r with
  | zero => simp [D.start]
  | succ r ih =>
    rw [pow_succ,Nat.mul_assoc,Nat.mul_succ]
    exact (Nat.mul_le_mul_left _ (shrink (by positivity) (D.reduce xs small) _)).trans ih

include small in
theorem finished {r : Nat} (enough : n < 2^r) (i : Fin n) :
    0 < D.rows xs (2^s * r) i := by
  have done : D.remaining xs (2^s * r) = 0 := by
    by_contra! no
    have le := Nat.mul_le_mul_left (2^r) (Nat.one_le_iff_ne_zero.mpr no)
    rw [Nat.mul_one] at le
    exact (Nat.not_lt_of_le (le.trans (D.left_bound xs small r))) enough
  have le : initial (D.rows xs (2^s * r)) i ≤ D.remaining xs (2^s * r) :=
    Finset.single_le_sum (f := initial (D.rows xs (2^s * r)))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  rw [done,initial] at le
  split at le <;> omega

def label (B : Nat) (pos : 0 < B) (i : Fin n) : Fin B :=
  ⟨(D.rows xs B i - 1) % B,Nat.mod_lt _ pos⟩

theorem label_eq (B : Nat) (pos : 0 < B) (i : Fin n) :
    (D.label xs B pos i).val = D.rows xs B i - 1 := by
  have h := D.rows_le xs B i
  exact Nat.mod_eq_of_lt (by omega)

include small in
theorem labeled {r : Nat} (enough : n < 2^r) (pos : 0 < 2^s * r)
    {i j : Fin n} {c : α} (mem : c ∈ xs) (li : D.uses c i = true)
    (rj : D.uses c j = true) (same : D.label xs _ pos i = D.label xs _ pos j) :
    D.wants c i = D.wants c j := by
  have l := D.finished xs small enough i
  have p := D.finished xs small enough j
  apply D.consistent xs mem li rj _ l
  have h := congrArg Fin.val same
  rw [D.label_eq,D.label_eq] at h
  omega

end Board

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar

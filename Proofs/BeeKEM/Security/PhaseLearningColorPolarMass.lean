module

public import Proofs.BeeKEM.Security.PhaseLearningColorPolar

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar

variable {α : Type} {n : Nat}

structure Board (α : Type) (n : Nat) where
  uses : α → Fin n → Bool
  wants : α → Fin n → Bool

namespace Board

variable (D : Board α n) (c : α) (w : Fin n → Nat) (b : Bool) (i : Fin n)

def tilt (b : Bool) (w : Fin n → Nat) (i : Fin n) :=
  if D.uses c i then if D.wants c i = b then 2 * w i else 0 else w i

def mass (v : Fin n → Nat) := ∑ j, v j

def side := decide (mass (D.tilt c false w) ≤ mass (D.tilt c true w))

def step := D.tilt c (D.side c w) w

theorem split :
    D.tilt c false w i + D.tilt c true w i = 2 * w i := by
  unfold tilt
  cases D.uses c i <;> cases D.wants c i <;> simp <;> omega

theorem mass_step : mass w ≤ mass (D.step c w) := by
  have eq : mass (D.tilt c false w) + mass (D.tilt c true w) = 2 * mass w := by
    simp only [mass,← Finset.sum_add_distrib,D.split,Finset.mul_sum]
  unfold step side
  by_cases h : mass (D.tilt c false w) ≤ mass (D.tilt c true w)
  · rw [decide_eq_true h]
    omega
  rw [decide_eq_false h]
  omega

theorem step_bound : D.step c w i ≤ (if D.uses c i then 2 else 1) * w i := by
  unfold step tilt
  cases D.uses c i <;> simp
  split <;> omega

theorem survives (yes : 0 < D.step c w i) :
    0 < w i ∧ (D.uses c i = true → D.wants c i = D.side c w) := by
  constructor
  · by_contra! h
    have le := D.step_bound c w i
    rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at le
    omega
  intro active
  by_contra no
  simp [step,tilt,active,no] at yes

def play (w : Fin n → Nat) : List α → Fin n → Nat
  | [] => w
  | x::xs => D.step x (play w xs)

theorem mass_play (xs : List α) : mass w ≤ mass (D.play w xs) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (D.mass_step x _)

def count (i : Fin n) (xs : List α) := (xs.filter (fun x ↦ D.uses x i)).length

theorem play_bound (xs : List α) : D.play w xs i ≤ 2^(D.count i xs) * w i := by
  induction xs with
  | nil => simp [play,count]
  | cons x xs ih =>
    apply le_trans (D.step_bound x (D.play w xs) i)
    apply le_trans (Nat.mul_le_mul_left _ ih)
    cases on : D.uses x i <;> simp [count,on,pow_succ',Nat.mul_assoc]

theorem agree {w : Fin n → Nat} {xs : List α} {i j : Fin n} (mem : c ∈ xs)
    (left : 0 < D.play w xs i) (right : 0 < D.play w xs j)
    (li : D.uses c i = true) (rj : D.uses c j = true) :
    D.wants c i = D.wants c j := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨p,h⟩ := D.survives x (D.play w xs) i left
    obtain ⟨q,g⟩ := D.survives x (D.play w xs) j right
    rcases List.mem_cons.mp mem with rfl | later
    · exact (h li).trans (g rj).symm
    exact ih later p q

end Board

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar

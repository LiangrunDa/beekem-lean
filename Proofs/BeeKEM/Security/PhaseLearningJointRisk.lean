module

public import Proofs.BeeKEM.Security.PhaseLearningJointFit
public import Proofs.BeeKEM.Security.PhaseLearningJointGap
public import Proofs.BeeKEM.Security.PhaseLearningJointExceptions

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Profile)
open HeldOut (Trace)
open Pack.Keyed (Policy)
variable {P : Suite} {m q h n B W w t k : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (S : Sources P Unit)

local notation "ν" => law (draws S m q h) (uniform n)
local notation "τ" => run k G f A
local notation "Ω" => Coins (Draw P m q h) (Bits n)

variable (C : Teach.Plan m q B W) (Y : Fin w → Pair m)

def Regular (a b : ℝ) : Prop :=
  ∃ (pool : Set (Trace m)) (D : Nat),
    Feasible C k pool ∧ Small C k pool D ∧ (D : ℝ) ≤ a ∧
    (ν).real {ω | ¬ Eligible k pool (τ ω)} ≤ b

def train (pw : 0 < w) (t i : Nat) : Policy P m q h B :=
  learn P h C k fun j ↦ Y (select pw t i j)

variable {k G f A S Y C} {a b : ℝ}

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] in
theorem train_eq (pw : 0 < w) (s : Fin (w^t)) :
    train (P := P) (h := h) k C Y pw t s.val = learn P h C k (list Y s) := by
  rw [train,select_eq pw]
  rfl

theorem Regular.bound (ok : Regular k G f A S C a b)
    (pw : 0 < w) (lawful : Matched ν τ Y) (t : Nat) :
    mean (fun i : Fin (w^t) ↦
      risk k G f A S (Policy.profile (fun _ ↦ train k C Y pw t i.val))) ≤
        ((t+1 : Nat) : ℝ) * b + a / ((t+1 : Nat) : ℝ) := by
  obtain ⟨pool,D,existsD,size,count,price⟩ := ok
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left price (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right count (Nat.cast_nonneg _)))
  let E (s : Fin (w^t)) :=
    {ω : Ω | failure k (Policy.profile (fun _ ↦ train k C Y pw t s.val)) ω.1 (τ ω)}
  refine exceptions (bad := {z | ¬Eligible k pool z}) pw lawful (size.limit t) E ?_
  rintro s ω ⟨side,score,miss⟩ clean good fits
  apply miss
  simp only [train_eq pw s]
  exact existsD.qualifies (fun j ↦ by_contra fun h ↦ clean ⟨j,h⟩) fits
    (not_not.mp good) side score ω.1

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

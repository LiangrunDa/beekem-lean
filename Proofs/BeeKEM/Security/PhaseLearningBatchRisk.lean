module

public import Proofs.BeeKEM.Security.PhaseLearningBatchPlan
public import Proofs.BeeKEM.Security.PhaseLearningJointGap
public import Proofs.BeeKEM.Security.PhaseLearningJointExceptions

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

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
local notation "τ" => Joint.run k G f A
local notation "Ω" => Coins (Draw P m q h) (Bits n)

open Joint (Pair)

variable (C : Plan m q B W) (Y : Fin w → Pair m)

def Trains (pool : Set (Trace m)) : Prop :=
  ∀ t (v : Fin t → Pair m), (∀ i, Joint.Eligible k pool (v i)) → (data C k v).check k = true

def Regular (b : ℝ) : Prop :=
  ∃ pool, Trains k C pool ∧ (ν).real {ω | ¬Joint.Eligible k pool (τ ω)} ≤ b

def cost (s : Fin (w^t)) : ℝ :=
  if (data C k (list Y s)).check k then 0 else 1

noncomputable def penalty (t : Nat) := mean (cost (t := t) k C Y)

def train (pw : 0 < w) (t i : Nat) : Policy P m q h B :=
  learn P h C k fun j ↦ Y (select pw t i j)

variable {k G f A S Y C} {b : ℝ} {a : Nat}

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] in
theorem train_eq (pw : 0 < w) (s : Fin (w^t)) :
    train (P := P) (h := h) k C Y pw t s.val = learn P h C k (list Y s) := by
  rw [train,select_eq pw]
  rfl

theorem fit_risk (pw : 0 < w) (pa : 0 < a) (lawful : Matched ν τ Y) (r : Nat) :
    let l := a * (Teach.capacity m q B W+r)
    mean (fun i : Fin (w^l) ↦
      Joint.risk k G f A S (Policy.profile (fun _ ↦ train k C Y pw l i.val))) ≤
        penalty k C Y l + 1 / (2:ℝ)^r + 1 / (a:ℝ) := by
  dsimp only
  simp_rw [train_eq pw]
  refine generalize pw pa (code_size m q B W).le lawful (reject C.field k) r
    (fun s ↦ code C k (list Y s)) (cost k C Y) ?_ ?_
  · intro s
    unfold cost
    split <;> simp
  · intro s j miss
    unfold cost
    split
    · rename_i valid
      exact False.elim (passes C k (list Y s) valid j miss)
    · exact le_rfl

theorem Regular.penalty_le (ok : Regular k G f A S C b) (pw : 0 < w)
    (lawful : Matched ν τ Y) (t : Nat) : penalty k C Y t ≤ t * b := by
  classical
  obtain ⟨pool,fits,price⟩ := ok
  let E := {v | ¬ Joint.Eligible k pool v}
  have le : (ν).real (τ ⁻¹' E) ≤ b := price
  rw [lawful] at le
  refine le_trans ?_ ((Teach.train_bad pw E Y t).trans
    (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)))
  apply Common.Sample.mean_le
  intro s
  by_cases h : Teach.spoilt E Y s
  · rw [Set.indicator_of_mem (show s ∈ {v | Teach.spoilt E Y v} from h)]
    unfold cost
    split <;> simp
  · have yes := fits t (list Y s) (fun i ↦ by_contra fun no ↦ h ⟨i,no⟩)
    rw [Set.indicator_of_notMem (show s ∉ {v | Teach.spoilt E Y v} from h)]
    simp [cost,yes]

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

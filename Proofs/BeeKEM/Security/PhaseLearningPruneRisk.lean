module

public import Proofs.BeeKEM.Security.PhaseLearningPrunePlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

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

def AtSize (t : Nat) (b : ℝ) : Prop :=
  ∃ good, Ready C k t good ∧ (ν).real {ω | τ ω ∉ good} ≤ b

def train (pw : 0 < w) (t i : Nat) : Policy P m q h B :=
  learn P h C k fun j ↦ Y (select pw t i j)

variable {k G f A S Y C} {b : ℝ} {a : Nat}

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] in
theorem train_eq (pw : 0 < w) (s : Fin (w^t)) :
    train (P := P) (h := h) k C Y pw t s.val = learn P h C k (list Y s) := by
  rw [train,select_eq pw]
  rfl

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] in
theorem actual (ω : Ω) (side : Bool) : Replayed (τ ω side) :=
  Replayed.derived G f (A (Derived.tags ω.1)) k (fun _ ↦ side) ω.1 ω.2

theorem risk_le (pw : 0 < w) (s : Fin (w^t)) :
    Joint.risk k G f A S (Policy.profile (fun _ ↦ train k C Y pw t s.val)) ≤
      (ν).real (τ ⁻¹' reject C.field k (code C k (list Y s))) := by
  simp_rw [train_eq pw]
  refine measureReal_mono ?_
  intro ω miss
  exact failure C k _ (actual ω) ω.1 miss

theorem AtSize.bound (pw : 0 < w) (pa : 0 < a) (lawful : Matched ν τ Y) (r : Nat)
    (ok : AtSize k G f A S C (a*(Teach.capacity m q B W+r)) b) :
    let l := a * (Teach.capacity m q B W+r)
    mean (fun i : Fin (w^l) ↦
      Joint.risk k G f A S (Policy.profile (fun _ ↦ train k C Y pw l i.val))) ≤
        l * b + 1 / (2:ℝ)^r + 1 / (a:ℝ) := by
  classical
  obtain ⟨good,fits,price⟩ := ok
  let l := a * (Teach.capacity m q B W+r)
  let E := goodᶜ
  let cost := {s : Fin (w^l) | Teach.spoilt E Y s}.indicator (fun _ ↦ (1 : ℝ))
  have le : (ν).real (τ ⁻¹' E) ≤ b := price
  rw [lawful] at le
  have upper : mean cost ≤ l*b :=
    (Teach.train_bad pw E Y l).trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))
  have nn : ∀ s, 0 ≤ cost s :=
    fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have bad (s : Fin (w^l)) (j) (miss : list Y s j ∈
      reject C.field k (code C k (list Y s))) : 1 ≤ cost s := by
    have spoiled : Teach.spoilt E Y s := by
      by_contra clean
      exact passes C k _ (fits _ fun i ↦ by_contra fun no ↦ clean ⟨i,no⟩) j miss
    exact le_of_eq (Set.indicator_of_mem (show s ∈ {s | Teach.spoilt E Y s} from spoiled)
      (fun _ ↦ (1 : ℝ))).symm
  have est := generalize pw pa (code_size m q B W).le lawful (reject C.field k) r
    (fun s ↦ code C k (list Y s)) cost nn bad
  exact (Common.Sample.mean_le (fun s ↦ risk_le pw s)).trans
    (est.trans (add_le_add (add_le_add upper le_rfl) le_rfl))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

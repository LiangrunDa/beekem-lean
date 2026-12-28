module

public import Proofs.BeeKEM.Security.PositionSensitive
public import Proofs.BeeKEM.Security.LotteryDesign

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Focus

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Lottery

variable {P : Suite} {n m q h k L d M : Nat}

abbrev Checks (m q : Nat) := Slot q → Residual.Rule m
abbrev Tables (m q k L M : Nat) := Slot q → Design m q k L M

def checks (J : Tables m q k L M) : Checks m q := fun i ↦ (J i).ok

variable (ok : Checks m q) {Ω : Type} (D : Data (User m) Ω P n)
    (f : Transform Ω n) (B : Ω → Player P n m) (k : Nat)
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def step (i : Slot q) (b : Bool) : ℝ :=
  (law μ (uniform n)).real (Position.event (D.derivedView f B k)
    (Residual.outside (ok i) k) i.val b)

noncomputable def rest : ℝ := ∑ i, diff (step ok D f B k μ i)

noncomputable def risk : ℝ :=
  ∑ i, (law μ (uniform n)).real
    (Position.sensitive (D.derivedView f B k) (Residual.outside (ok i) k) i.val)

omit [Countable Ω] [MeasurableSingletonClass Ω] in
theorem rest_le : |rest ok D f B k μ| ≤ risk ok D f B k μ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i _ ↦ Position.sensitive_bound _ _ _ _

theorem step_eq (i : Slot q) :
    diff (step ok D f B k μ i) =
      diff (slice D f B k μ (Residual.splitPlan (base m q) (ok i)).part i 0) := by
  have once : ∀ x, (D.derivedView f B k x).Once (fun _ ↦ True) :=
    fun x ↦ (D.publicInputs x).tree_once (B x) k _
  rw [diff, step, step, Residual.mark (base m q) (ok i) D f B k i,
    Residual.mark (base m q) (ok i) D f B k i]
  exact (Position.step _ once (law μ (uniform n)) i.val).symm

theorem constant (g : Residual.Rule m) (queries : ∀ x, Game.QueryBound (B x) (q+1)) :
    rest (q := q) (fun _ ↦ g) D f B k μ = diff (Residual.rate g D f B k μ) := by
  rw [Residual.zero_sum (base m q) g D f B k μ queries]
  exact Finset.sum_congr rfl fun i _ ↦ step_eq (fun _ ↦ g) D f B k μ i

theorem weighted (J : Tables m q k L M) (queries : ∀ x, Game.QueryBound (B x) (q+1)) :
    (M : ℝ) * (diff (fun b ↦ (law μ (uniform n)).real (D.derivedEvent f B k b)) -
      rest (checks J) D f B k μ) =
      ∑ i : Slot q, ∑ r, diff (slice D f B k μ (plan (J i) r).part i 1) := by
  rw [Screen.sum D f B k μ queries, rest, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [step_eq, diff, Select.slice_sum D f B k μ
    (Residual.splitPlan (base m q) (J i).ok).part i true,
    Select.slice_sum D f B k μ (Residual.splitPlan (base m q) (J i).ok).part i false]
  simp only [checks, Fin.sum_univ_succ, diff, Finset.sum_sub_distrib,
    Lottery.slice_sum]
  ring

end Proofs.BeeKEM.Security.Live.Wide.Select.Focus

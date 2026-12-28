module

public import Proofs.BeeKEM.Security.PhaseAutoScale
public import Proofs.BeeKEM.Security.Accuracy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)

variable {q h L N : Nat → Nat}

open Residual (Amount magnitude)

variable {a r u : Amount} {cost : Bool → Amount} {d : Nat}

def BoundAt (a : Amount) (N : Nat → Nat) (d : Nat) : Prop :=
  ∃ err rem : Nat → Nat → ℝ≥0∞, Accuracy d err ∧ UniformSmall rem ∧
    ∀ z k, 1 ≤ k → magnitude (fun i j ↦ a i j / (N i : ℝ)) z k ≤ err z k + rem z k

theorem BoundAt.small (pos : ∀ z, 0 < N z) (pn : PolyBound N)
    (all : ∀ d, BoundAt a N d) : UniformSmall (magnitude a) :=
  restore pos pn (UniformSmall.by_approximation fun d ↦ all d)

theorem Estimate.direct (bound : Estimate N q h L a cost r u)
    (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (risk : Accuracy d (magnitude r))
    (test : UniformSmall (magnitude (cost false))) : BoundAt a N d := by
  refine ⟨_,_,risk,charge_small pq ph pl test,?_⟩
  intro z k hk
  simp only [magnitude, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((bound z k hk).reduced.trans
    (add_le_add (le_abs_self _) le_rfl))

theorem Estimate.checked (bound : Estimate N q h L a cost r u)
    (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (miss : Accuracy d (magnitude u))
    (test : ∀ b, UniformSmall (magnitude (cost b))) : BoundAt a N d := by
  have c := fun b ↦ charge_small pq ph pl (test b)
  refine ⟨_,_,miss,(c false).add (c true),?_⟩
  intro z k hk
  simp only [magnitude, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_add (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact ENNReal.ofReal_le_ofReal ((bound z k hk).covered.trans
    (add_le_add (le_abs_self _) le_rfl))

end Proofs.BeeKEM.Security.Live.Phase.Auto

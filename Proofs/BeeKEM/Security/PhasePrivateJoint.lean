module

public import Proofs.BeeKEM.Security.PhasePrivateFiltered
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredDirect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open Learning Learning.BatchFit Learning.BatchFit.Prune
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

open Prune.Tally (margin portion yes Balanced FiniteBalance)

theorem portion_prod {α : Type*} [Fintype α] {u : Nat} (p : Fin u × α → Bool) :
    portion p = mean fun i ↦ portion fun y ↦ p (i,y) := by
  simp only [portion,yes,mean,Finset.natCast_card_filter,
    Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← Finset.sum_div]
  rw [div_div,mul_comm]

theorem margin_prod {α : Type*} [Fintype α] {u : Nat} (p : Bool → Fin u × α → Bool) :
    margin p = mean fun i ↦ margin fun b y ↦ p b (i,y) := by
  simp only [margin,portion_prod,Lottery.Retry.mean_diff]

open Residual (Amount magnitude)
open Randomize (avg)

variable {Ω : Nat → Type} [∀ z, Fintype (Ω z)] {r q : Nat → Nat}

def joint (r : Nat → Nat) (p : Nat → ∀ z, Nat → Bool → Ω z → Bool) (z k : Nat)
    (b : Bool) (s : Fin (count r z) × Ω z) := p s.1.val z k b s.2

theorem joint_iff {p : Nat → ∀ z, Nat → Bool → Ω z → Bool} {a : Nat → Amount}
    (eq : ∀ i z k, a i z k = margin (p i z k))
    (stable : ∀ i z k, p i z k = p i z (cap (q z+1) k))
    (pos : ∀ z, 0 < Fintype.card (Ω z)) :
    UniformSmall (magnitude (avg (count r) a)) ↔ FiniteBalance q (joint r p) := by
  have close : avg (count r) a = fun z k ↦ margin (joint r p z k) := by
    funext z k
    rw [margin_prod]
    exact congrArg mean (funext fun i ↦ eq i.val z k)
  have full (z : Nat) : 0 < Fintype.card (Fin (count r z) × Ω z) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos (positive r z) (pos z)
  rw [close]
  refine (Tally.balanced_iff _ full).trans (Tally.finite_iff ?_)
  intro z k
  funext b s
  exact congrFun (congrFun (stable s.1.val z k) b) s.2

end Proofs.BeeKEM.Security.Live.Phase.Private

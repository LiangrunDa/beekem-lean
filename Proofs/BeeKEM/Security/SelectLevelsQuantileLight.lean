module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileCharge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Admission

open Replay.Mixed (Seed)
open Neighborhood (Coord)

variable {R : Nat → Nat} {d : Target.Selectors m q} {p : PublicEvent m} {C : References m q}

def Ancestors (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ B : Nat → Nat, PolyBound B ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t,
    Density.Needed (Varying.positive q z) k (d z).2.2.1 (p z k) t →
      Intervals.minimum (Varying.positive q z) (d z).2.2.1 t ≤ B z

def Light (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ r : Nat → Nat, Cover.Logarithmic r ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t,
    Density.Needed (Varying.positive q z) k (d z).2.2.1 (p z k) t →
      Intervals.load (Varying.positive q z) k (d z).2.2.1 t ≤ r z

theorem AffordableOn.ancestors (ok : AffordableOn C R d p)
    (cost : PolyBound (fun z ↦ (2*height q z)^R z)) : Ancestors d p := by
  obtain ⟨_,poly,_,all⟩ := ok
  refine ⟨_,cost.mul poly,fun z k hk le t need ↦ ?_⟩
  obtain ⟨a,paid⟩ := all z k hk le t need
  exact paid.minimum_le (Varying.positive q z)

theorem AdjustableOn.ancestors_zero (ok : AdjustableOn C (fun _ ↦ 0) d p) :
    Ancestors d p :=
  ok.zero.ancestors (by simpa only [pow_zero] using PolyBound.const 1)

theorem AdjustableOn.ancestors (pm : PolyBound m) (pq : PolyBound q)
    (D : EditBudget q R) (ok : AdjustableOn C R d p) : Ancestors d p :=
  (ok.edits pm pq D).ancestors (by
    simpa only [mul_pow] using (Cover.log_iff.mp D.mask.logarithmic).mul D.colors)

theorem exp_le_of_nat {x : ℝ} {r : Nat} (le : x ≤ r) :
    Real.exp x ≤ (↑((2^r)^2 : Nat) : ℝ) := by
  have e : Real.exp ((r : ℝ) * (1/2)) ≤ (2 : ℝ)^r := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (by simpa only [one_add_one_eq_two] using Intervals.Weight.exp_half_le zero_le_one le_rfl) _
  push_cast
  apply (Real.exp_le_exp.mpr le).trans
  have high := pow_le_pow_left₀ (Real.exp_pos _).le e 2
  rw [sq (Real.exp _),← Real.exp_add,show (r : ℝ)*(1/2) + r*(1/2) = r by ring] at high
  exact high

theorem Ancestors.affordable (pq : PolyBound q) (ok : Ancestors d p) (light : Light d p)
    (R : Nat → Nat) : AffordableOn (IntervalBudget.flatRefs m pq) R d p := by
  obtain ⟨B,poly,all⟩ := ok
  obtain ⟨r,log,lim⟩ := light
  have scale := Phase.Learning.BatchFit.Many.Meter.pow_poly (Cover.log_iff.mp log) 2
  refine ⟨_,(poly.mul scale).add (PolyBound.const 1),fun _ ↦ Nat.succ_pos _,
    fun z k hk le t need ↦ ?_⟩
  have top := (need.2.1.checked need.2.2.1).mpr need.2.2.2.2
  have cost := Intervals.fee_of_load (all z k hk le t need)
    (exp_le_of_nat (lim z k hk le t need))
  exact Intervals.payable top (cost.trans (Nat.le_succ _)) (R z)

end Admission

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

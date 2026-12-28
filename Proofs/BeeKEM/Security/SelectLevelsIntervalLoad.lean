module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalFamily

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

open Registration

structure LoadBudget where
  rate : Nat → Nat
  rows : Nat → Nat
  size : Nat → Nat
  powers : PolyBound (fun z ↦ (rate z + 2)^rows z)
  volume : PolyBound size

namespace LoadBudget

variable (D : LoadBudget)

def budget : IntervalBudget :=
  ⟨_,(D.powers.mul D.volume).add (PolyBound.const 1),fun _ ↦ Nat.succ_pos _⟩

def holds (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    let hh := Varying.positive q z
    Screen.Accept k i.val t → ¬ (Profile.entire (m z) (q z)).OutsideWallet t.log k →
      TracePlan.CheckedOld hh k i t →
        TracePlan.count hh i t ≤ D.rows z ∧ TracePlan.volume hh i t ≤ D.size z ∧
        Intervals.load hh k i t ≤ (D.rate z : ℝ) * (TracePlan.count hh i t + 1 : ℝ)

theorem funded {d : Target.Selectors m q} {z k : Nat} {t : Transcript (User (m z))}
    (ok : D.holds d z k t) : D.budget.fits d z k t := by
  intro hit bad yes
  obtain ⟨few,vol,lim⟩ := ok hit bad yes
  exact (Intervals.fee_bound few vol lim).trans (Nat.le_succ _)

theorem between (pm : PolyBound m) (pq : PolyBound q) (R : Nat → Nat)
    (d : Target.Selectors m q) :
    BetweenEvents q (overdue d) ((D.budget.refs pm pq).pending (.full R) d)
      (exceptFor (D.holds d)) := by
  intro z k pos le t run
  obtain ⟨left,right⟩ := D.budget.between pm pq R d z k pos le t run
  exact ⟨left,fun no ↦ (right no).imp_right fun over paid ↦ over (D.funded paid)⟩

theorem common (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q) :
    Admission.Common d (D.holds d) :=
  (Admission.common_between pm pq (EditBudget.fixed pq 0)).mpr ⟨_,D.between pm pq _ d⟩

end LoadBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

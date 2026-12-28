module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalScale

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

structure IntervalBudget where
  amount : Nat → Nat
  poly : PolyBound amount
  pos : ∀ z, 0 < amount z

namespace IntervalBudget

variable (J : IntervalBudget)

def flatRefs (m : Nat → Nat) (pq : PolyBound q) : References m q :=
  ⟨fun z ↦ height q z + 1,(poly_height pq).add (PolyBound.const 1),
    fun z _ ↦ Strata.flat (m z) (q z)⟩

noncomputable def refs (pm : PolyBound m) (pq : PolyBound q) : References m q :=
  Admission.thicken pm pq (flatRefs m pq) J.poly J.pos

def fits (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    Screen.Accept k i.val t → ¬ (Profile.entire (m z) (q z)).OutsideWallet t.log k →
      TracePlan.CheckedOld (Varying.positive q z) k i t →
        Intervals.fee (Varying.positive q z) k i t ≤ J.amount z

theorem between (pm : PolyBound m) (pq : PolyBound q) (R : Nat → Nat)
    (d : Target.Selectors m q) :
    BetweenEvents q (overdue d) ((J.refs pm pq).pending (.full R) d) (exceptFor (J.fits d)) := by
  apply Admission.all_iff.mp
  rintro z k _ _ t ⟨funded,run,hit,bad,yes⟩
  exact Intervals.serve ((run.checked hit).mpr yes) (J.pos z) (funded hit bad yes) (R z)

theorem common (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q) :
    Admission.Common d (J.fits d) :=
  (Admission.common_between pm pq (EditBudget.fixed pq 0)).mpr ⟨_,J.between pm pq _ d⟩

end IntervalBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

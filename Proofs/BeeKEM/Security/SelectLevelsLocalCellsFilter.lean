module

public import Proofs.BeeKEM.Security.SelectLevelsLocalCellsGate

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

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

namespace LocalCells

open FinalTests (markTest absentTest both negate)
open Cost (Tick)
variable (pm : PolyBound m) (pq : PolyBound q)
    (d : Target.Selectors m q) (C : References m q)

theorem anchor {t : Transcript (User (m z))}
    (ok : ((absentTest pm pq d C).run z k t).value = true) :
    (Replay.anchor t.log).value ≤ q z+1 := by
  by_contra large
  simp [absentTest,Grow.absent,large] at ok

theorem gate {t : Transcript (User (m z))}
    (ok : ((missedTest pm pq d C).run z k t).value = true) :
    ((eligibleTest pm pq d).run z k t).value = true := by
  unfold eligibleTest
  simp only [missedTest,both,Tick.both_true] at ok ⊢
  have small := anchor pm pq d C ok.1.2
  refine ⟨⟨ok.1.1,?_⟩,ok.2⟩
  exact (Grow.absent_iff _ _ _ _ small).mpr
    ⟨((Grow.absent_iff _ _ _ _ small).mp ok.1.2).1,fun j ↦ Fin.elim0 j⟩

def Passed (d : Target.Selectors m q) (C : References m q) (z k : Nat)
    (t : Transcript (User (m z))) :=
  Screen.Accept k (d z).2.2.1.val t ∧ (Replay.anchor t.log).value ≤ q z+1 ∧
    ¬ (Profile.entire (m z) (q z)).OutsideWallet t.log k ∧
    (Evidence.byLog (q z) (height q z) k t).optimal.keep (d z).2.2.1 = height q z ∧
    ∀ j, ¬ serves d z k (C.table z k j) t

theorem passed_iff {t : Transcript (User (m z))} :
    FinalTests.event (missedTest pm pq d C) z k t ↔ Passed d C z k t := by
  rw [missedTest,FinalTests.difference]
  let i := (d z).2.2.1
  have marked : FinalTests.event (both (markTest pq d) (absentTest pm pq d C)) z k t ↔
      Screen.Accept k i.val t ∧ ((absentTest pm pq d C).run z k t).value = true := by
    simp only [FinalTests.event,both,scored,markTest,Tick.both_true,Grow.marked_iff,
      Screen.Accept,i,and_assoc]
  rw [marked]
  constructor
  · rintro ⟨⟨hit,yes⟩,no⟩
    have small := anchor pm pq d C yes
    obtain ⟨bad,miss⟩ := (Grow.absent_iff _ _ _ _ small).mp yes
    refine ⟨hit,small,bad,le_antisymm (Evidence.optimal_le _ _) (le_of_not_gt ?_),miss⟩
    intro lt
    exact no ((Grow.audit_iff _ _ _ t small).mpr ⟨hit,lt⟩)
  rintro ⟨hit,small,bad,full,miss⟩
  exact ⟨⟨hit,(Grow.absent_iff _ _ _ _ small).mpr ⟨bad,miss⟩⟩,
    fun yes ↦ full.not_lt ((Grow.audit_iff _ _ _ t small).mp yes).2⟩

end LocalCells

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

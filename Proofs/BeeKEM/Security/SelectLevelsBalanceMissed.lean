module

public import Proofs.BeeKEM.Security.SelectLevelsBalanceAbsent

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

namespace FinalTests

open Agreement
open EndFilter (Test wrap scored)

variable {r : Nat → Nat} {d : Target.Selectors m q} {u : Spot.Test m q}
    {w : Nat → Nat} {z k : Nat}

open Cost (Tick scanBound scan_poly someOf_steps)
open Attention (missed serves)

def negate (u : Spot.Test m q) : Spot.Test m q where
  run z k t := (u.run z k t).map Bool.not
  cheap := by
    obtain ⟨p,hp,le⟩ := u.cheap
    exact ⟨_,hp.add (PolyBound.const 1),fun z k pos t len views ↦
      Nat.add_le_add_right (le z k pos t len views) 1⟩

theorem difference (u v : Spot.Test m q) (z k t) :
    event (both u (negate v)) z k t ↔ event u z k t ∧ ¬event v z k t := by
  simp only [event,EndFilter.scored,both,negate,Tick.both_true,Tick.map,Bool.not_eq_true',
    ← Bool.not_eq_true]
  exact ⟨fun h ↦ ⟨⟨h.1,h.2.1⟩,fun bad ↦ h.2.2 bad.2⟩,
    fun h ↦ ⟨h.1.1,h.1.2,fun yes ↦ h.2 ⟨h.1.1,yes⟩⟩⟩

variable (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q) (C : References m q)

def markTest : Spot.Test m q where
  run z _ := Grow.marked (m := m z) (d z).2.2.1
  cheap := by
    have fee := scan_poly (pq.add (PolyBound.const 1)) (PolyBound.const 4)
    refine ⟨_,(fee.add fee).add (PolyBound.const 1),?_⟩
    intro z k _ t len _
    unfold Grow.marked Tick.both
    apply Nat.add_le_add_right _ 1
    apply Nat.add_le_add <;> exact someOf_steps len (fun _ _ ↦ le_rfl)

def absentTest : Spot.Test m q :=
  ⟨fun z k ↦ Grow.absent (C.table z k) (d z).2.2.1 k,
    _,Grow.absent_poly pm pq (poly_height pq) C.poly,fun _ _ _ _ ↦ Grow.absent_steps _ _ _ _⟩

def missedTest : Spot.Test m q :=
  both (both (markTest pq d) (absentTest pm pq d C)) (negate (overdueTest pm pq d))

theorem missed_iff : RealIff q (event (missedTest pm pq d C)) (missed d C) := by
  intro z k pos le t run
  rw [missedTest,difference,overdue_iff pm pq d z k pos le t run,
    ← denied_overdue d z k pos t run.log]
  have test : event (both (markTest pq d) (absentTest pm pq d C)) z k t ↔
      Screen.Accept k (d z).2.2.1.val t ∧
      ¬ (Profile.entire (m z) (q z)).OutsideWallet t.log k ∧
      ∀ j, ¬ serves d z k (C.table z k j) t := by
    simp only [event,EndFilter.scored,both,markTest,absentTest,Tick.both_true,Grow.marked_iff,
      Grow.absent_iff _ _ _ _ (anchor_bound run),serves,Screen.Accept,and_assoc]
  rw [test]
  constructor
  · rintro ⟨⟨hit,bad,no⟩,checked⟩
    exact ⟨⟨trivial,run,hit,bad,not_not.mp (fun gone ↦ checked ⟨hit,gone⟩)⟩,no⟩
  rintro ⟨⟨_,_,hit,bad,checked⟩,no⟩
  exact ⟨⟨hit,bad,no⟩,fun gone ↦ gone.2 checked⟩

theorem eligible_iff :
    RealIff q (event (missedTest pm pq d (References.empty m q))) (Attention.eligible d) := by
  intro z k pos le t run
  rw [missed_iff pm pq d _ z k pos le t run]
  exact ⟨And.left,fun yes ↦ ⟨yes,fun j ↦ Fin.elim0 j⟩⟩

end FinalTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

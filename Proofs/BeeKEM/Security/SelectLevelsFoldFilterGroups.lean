module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFilterClass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace RosterCases

open Varying (height poly_height)
open Registration
open RosterTest
open TracePlan (InitialClear Unseen extra)
open Folded.Threshold (overdue_iff)

def groups (m : Nat → Nat) (pq : PolyBound q) : Grouping m q where
  size _ := 4
  poly := PolyBound.const 4
  part _ k i t := (classify k i t).value
  code _ k := ⟨classify k,fun _ _ ↦ rfl⟩
  time := ⟨_,code_poly pq,fun _ k _ i _ len views ↦ classify_steps len views k i⟩

variable (d : Target.Selectors m q)

def part (a : Fin 4) : PublicEvent m := fun z k t ↦
  overdue d z k t ∧ (classify k (d z).2.2.1 t).value = a

def past : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t ∧ ¬ Unseen i t ∧ Found k i t 1

def future : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t ∧ ¬ Unseen i t ∧ ¬ Found k i t 1 ∧ Found k i t 2

def outside : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t ∧ InitialClear k i t ∧
    ¬ Disjoint (Subview.check k i t) (extra (Varying.positive q z) i t)

theorem apart {a b : Fin 4} (different : a ≠ b) (z k t) :
    part d a z k t → ¬ part d b z k t :=
  fun u v ↦ different (u.2.symm.trans v.2)

theorem partition (z k t) : overdue d z k t ↔ ∃ a, part d a z k t :=
  ⟨fun hit ↦ ⟨_,hit,rfl⟩,fun ⟨_,hit,_⟩ ↦ hit⟩

theorem test_iff (pm : PolyBound m) (pq : PolyBound q) (a : Fin 4) :
    RealIff q (FinalTests.event (Pinned.cell d (groups m pq) (FinalTests.overdueTest pm pq d)
      (fun _ ↦ a))) (part d a) := by
  intro z k pos le t run
  have eq := congrFun (Pinned.event_cell d (groups m pq) (FinalTests.overdueTest pm pq d)
    (fun _ ↦ a) z k) t
  exact (iff_of_eq eq).trans (and_congr (FinalTests.overdue_iff pm pq d z k pos le t run) Iff.rfl)

theorem first_three {a : Fin 4} (ne : a ≠ 3) (z k : Nat) (pos : 1 ≤ k)
    (t : Transcript (User (m z))) (run : Replay.RealLog (q z) (Varying.positive q z) k t) :
    part d a z k t ↔ Screen.Accept k (d z).2.2.1.val t ∧
      (classify k (d z).2.2.1 t).value = a := by
  rw [part,overdue_iff d pos run]
  refine ⟨fun ⟨⟨hit,_⟩,eq⟩ ↦ ⟨hit,eq⟩,fun ⟨hit,eq⟩ ↦ ⟨⟨hit,?_⟩,eq⟩⟩
  exact fun full ↦ ne (eq.symm.trans ((last_iff run hit pos).mpr
    ((Subview.check_iff run hit).mp full).1))

end RosterCases

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

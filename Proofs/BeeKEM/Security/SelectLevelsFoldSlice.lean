module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCodebookTest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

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

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

open Varying (height poly_height)
open Registration

namespace Slice

variable {d : Target.Selectors m q} {p w : PublicEvent m} {u v : Spot.Test m q}

def Detects (d : Target.Selectors m q) (u : Spot.Test m q) (p : PublicEvent m) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, Replay.RealLog (q z) (Varying.positive q z) k t →
    Screen.Accept k (d z).2.2.1.val t → ((u.run z k t).value = true ↔ p z k t)

def part (d : Target.Selectors m q) (p : PublicEvent m) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ p z k t

def rest (d : Target.Selectors m q) (p : PublicEvent m) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ ¬ p z k t

theorem split (d : Target.Selectors m q) (p : PublicEvent m) (z k : Nat) :
    Screen.Accept (U := User (m z)) k (d z).2.2.1.val =
      fun t ↦ rest d p z k t ∨ part d p z k t := by
  funext t
  apply propext
  unfold rest part
  tauto

theorem apart (d : Target.Selectors m q) (p : PublicEvent m) (z k t)
    (yes : part d p z k t) : ¬ rest d p z k t := fun bad ↦ bad.2 yes.2

theorem Detects.not (ok : Detects d u p) :
    Detects d (FinalTests.negate u) (fun z k t ↦ ¬p z k t) := by
  intro z k pos le t run hit
  simp only [FinalTests.negate,Cost.Tick.map,Bool.not_eq_true',← Bool.not_eq_true,
    ok z k pos le t run hit]

theorem Detects.and (left : Detects d u p) (right : Detects d v w) :
    Detects d (FinalTests.both u v) (fun z k t ↦ p z k t ∧ w z k t) := by
  intro z k pos le t run hit
  rw [FinalTests.both,Cost.Tick.both_true,left z k pos le t run hit,right z k pos le t run hit]

def marks (pq : PolyBound q) (d : Target.Selectors m q) : Spot.Test m q where
  run z _ := Grow.marked (d z).2.2.1
  cheap := by
    let fee := Cost.scan_poly (pq.add (PolyBound.const 1)) (PolyBound.const 4)
    refine ⟨_,(fee.add fee).add (PolyBound.const 1),?_⟩
    intro z k pos t len _
    unfold Grow.marked Cost.Tick.both
    apply Nat.add_le_add_right _ 1
    apply Nat.add_le_add <;> exact Cost.someOf_steps len (fun _ _ ↦ le_rfl)

theorem Detects.real (ok : Detects d u p) (pq : PolyBound q) :
    RealIff q (FinalTests.event (FinalTests.both (marks pq d) u)) (part d p) := by
  intro z k pos le t run
  simp only [FinalTests.event,EndFilter.scored,FinalTests.both,Cost.Tick.both_true,
    marks,Grow.marked_iff,← and_assoc]
  exact and_congr_right (ok z k pos le t run)

theorem Detects.realizes (ok : Detects d u p) {B : Rules m q}
    (yes : B.Adequate d p) (pm : PolyBound m) (pq : PolyBound q) :
    (B.directory d u pm pq).Realizes d (part d p) := by
  intro z k pos le
  obtain ⟨sound,unique,eq⟩ := B.realizes d u pm pq z k pos le
  refine ⟨sound,unique,fun t run ↦ Iff.trans ?_ (eq t run)⟩
  apply and_congr_right
  intro hit
  rw [ok z k pos le t run hit]
  exact (and_iff_left_of_imp (yes z k pos le t run hit)).symm

end Slice

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

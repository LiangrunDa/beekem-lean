module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSliceValue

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

def clear (d : Target.Selectors m q) : PublicEvent m := fun z k t ↦ ¬overdue d z k t

def conflict (d : Target.Selectors m q) (w : PublicEvent m) : PublicEvent m :=
  part d (fun z k t ↦ clear d z k t ∧ ¬w z k t)

def high (d : Target.Selectors m q) (w p : PublicEvent m) : PublicEvent m :=
  part d (fun z k t ↦ clear d z k t ∧ w z k t ∧ ¬p z k t)

def failed (d : Target.Selectors m q) (w p : PublicEvent m) : PublicEvent m :=
  fun z k t ↦ conflict d w z k t ∨ high d w p z k t

def rejected (d : Target.Selectors m q) (w p : PublicEvent m) : PublicEvent m :=
  fun z k t ↦ overdue d z k t ∨ failed d w p z k t

theorem different (d : Target.Selectors m q) (w p : PublicEvent m) (z k t)
    (yes : high d w p z k t) : ¬conflict d w z k t := fun bad ↦ bad.2.2 yes.2.2.1

theorem separate (d : Target.Selectors m q) (w p : PublicEvent m) (z k t)
    (yes : failed d w p z k t) : ¬overdue d z k t := yes.elim (·.2.1) (·.2.1)

theorem decompose (sub : RealSub q (part d p) (part d w))
    (safe : RealSub q (part d w) (part d (clear d))) :
    RealIff q (rest d p) (rejected d w p) := by
  intro z k pos le t run
  have part₁ := sub z k pos le t run
  have part₂ := safe z k pos le t run
  have hit := (Folded.Threshold.overdue_iff d pos run).mp
  simp only [rejected,failed,conflict,high,part,clear,rest] at part₁ part₂ ⊢
  tauto

theorem detect_clear (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q) :
    Detects d (FinalTests.negate (FinalTests.overdueTest pm pq d)) (clear d) := by
  apply Detects.not
  intro z k pos le t run hit
  have eq := FinalTests.overdue_iff pm pq d z k pos le t run
  exact (and_iff_right hit.1).symm.trans eq

theorem clear_iff {z k : Nat} {t : Transcript (User (m z))} (pos : 1 ≤ k)
    (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k (d z).2.2.1.val t) :
    clear d z k t ↔ Cuts.Full (Varying.positive q z) k (d z).2.2.1 t := by
  rw [clear,Folded.Threshold.overdue_iff d pos run,and_iff_right hit,not_not]

end Slice

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

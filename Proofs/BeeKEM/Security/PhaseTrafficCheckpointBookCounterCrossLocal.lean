module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterLocalView
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterCrossCode

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Counter

namespace Cross

open Live.Wave
open Growing.RepeatedRecovery.Broadcast.CommonRound
open Wide.Select.Meter (Actor)
open Private (Original Tagged RawFast FlexFast DrawCode rawPlayer flexPlayer count)

open Recovery

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
theorem permitted (more : Bool) :
    Local.test (field plan) (fun _ ↦ true) (Local.boot 1 29) (requests more) = true := by
  cases more <;> decide +kernel

theorem allowed (P : Suite) (n : Nat) (flip : Bool) (vote : Vote) :
    Local.Allowed (field plan) (fun _ ↦ true) ((Machine.code (code flip vote P n)).player 30) := by
  intro init
  have : Nonempty (Response (User 1) P (n+1)) := ⟨.inr none⟩
  rw [Local.follows_iff]
  intro rs b p
  obtain ⟨more,rfl⟩ := path p
  exact permitted more

private theorem board (P : Suite) (n : Nat) (flip : Bool) (vote : Vote) (j z k : Nat) :
    Local.Board.Covers (flags rules j z k) (Options.marks options j z k)
      ((Machine.code (code flip vote P n)).player 30) := by
  apply Local.Board.Covers.of_one (i := 0)
  have same : Options.marks options j z k 0 = fun _ ↦ true := by
    funext x
    change (Vector.replicate 2 true)[x.val] = true
    rw [Vector.getElem_replicate]
  rw [same]
  exact allowed P n flip vote

variable (vote : Vote) (P : Nat → Suite) (n : Nat → Nat)

theorem raw_local : Local.Raw options (flags rules) (plain vote P n) := by
  intro z k _ _ j _
  change Local.Board.Covers _ _ ((Private.fix (plain vote P n) j.val z).player 30)
  rw [Private.fix_eq]
  exact board (P z) (n z) (coin j.val) vote j.val z k

theorem flex_local : Local.Flex options (flags rules) (derived vote P n) := by
  intro z k _ _ j tags
  change Local.Board.Covers _ _ (((Private.fix (derived vote P n) j.val z) tags).value.player 30)
  rw [Private.fix_eq]
  exact board (P z) (n z) (coin j.val != decide (tags 0 = tags 1)) vote j.val z k

end Cross

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

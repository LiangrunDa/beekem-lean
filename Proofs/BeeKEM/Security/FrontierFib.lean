module

public import Proofs.BeeKEM.Security.FrontierJointCost
public import Proofs.BeeKEM.Security.FrontierPosted

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset Online TracePlan Accounting

variable {m q h k : Nat} {p : 0 < h} {i : Slot q} {t : Transcript (User m)}
variable (run : Replay.RealLog q p k t) (hit : Screen.Accept k i.val t) (full : Cuts.Full p k i t)
include run hit full

theorem joint :
    Cuts.total p k i t + Cuts.edits p k i t + 1 ≤ q + (emptyReads t).card := by
  have size := (Nat.add_le_add_right (Cuts.total_le run hit full) _).trans (touched_all run hit)
  have read := edits_read run hit
  omega

theorem fib_all : Cuts.price p k i t ≤ Nat.fib (q + (emptyReads t).card) :=
  price_fib.trans (Nat.fib_mono (joint run hit full))

theorem fib (vis : Visible t) : Cuts.price p k i t ≤ Nat.fib q := by
  simpa only [no_empty vis,card_empty,add_zero] using fib_all run hit full

theorem thirds (vis : Visible t) : 3 * Cuts.edits p k i t + 1 ≤ q := by
  have bound := joint run hit full
  rw [no_empty vis,card_empty,add_zero,Cuts.total,Cuts.edits] at bound
  unfold Cuts.edits
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

module

public import Proofs.BeeKEM.Security.FrontierTraffic
public import Proofs.BeeKEM.Security.SelectLevelsFoldWalletRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset Online TracePlan Accounting

variable {m q h k : Nat} {p : 0 < h} {i : Slot q} {t : Transcript (User m)}

theorem silent (run : Replay.RealLog q p k t) (hit : Screen.Accept k i.val t)
    (none : ∀ x s, Query.compromise x s ∉ t.log) :
    Cuts.Full p k i t ∧ Cuts.price p k i t = 1 := by
  have empty : Exposure.reports t = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨x,s⟩ mem
    exact none x s (Scan.mem_leaks.mp (List.mem_toFinset.mp mem))
  apply Accounting.local_zero run hit
  simp [localBound,walletBound,empty]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

import Proofs.BeeKEM.Security.GeneralTimingPublished
import Proofs.BeeKEM.Security.GeneralRecoveryTail
import Proofs.BeeKEM.Security.GeneralRosterReturned

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing.CutLabel

variable {m k q h r u : Nat} {g : DAG} {qs front back : List (Query (User m))}
  {x : User m} {s : View} {hh : 0 < h}

def candidates (q k : Nat) (qs : List (Query (User m))) (x : User m) (s : View) : Finset Nat :=
  insert (q+2) ((Finset.Icc 1 (q+1)).filter fun j ↦ Scan.issuedAfter qs s x j < k)

def cut (q k : Nat) (qs : List (Query (User m))) (x : User m) (s : View) : Nat :=
  (candidates q k qs x s).min' ⟨q+2, Finset.mem_insert_self ..⟩

theorem cut_bounds : 1 ≤ cut q k qs x s ∧ cut q k qs x s ≤ q+2 := by
  refine ⟨?_, Finset.min'_le _ _ (Finset.mem_insert_self ..)⟩
  have mem : cut q k qs x s ∈ candidates q k qs x s := Finset.min'_mem ..
  rcases Finset.mem_insert.mp mem with h | h
  · omega
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1

theorem cut_iff (pos : 0 < u) (bound : u ≤ q+1) :
    cut q k qs x s ≤ u ↔ Scan.issuedAfter qs s x u < k := by
  constructor
  · intro before
    have mem : cut q k qs x s ∈ candidates q k qs x s := Finset.min'_mem ..
    rcases Finset.mem_insert.mp mem with h | h
    · omega
    · exact (Scan.issuedAfter_antitone before).trans_lt (Finset.mem_filter.mp h).2
  · intro kept
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨pos,bound⟩,kept⟩))

def initial (k : Nat) (qs : List (Query (User m))) (x : User m) (s : View) : Bool :=
  decide (Scan.later qs s x (Scan.lastAdd qs s x) < k)

theorem exact_members (atLeak : AtLeak g qs x s front back r) (a : Address m q h) :
    a ∈ Scan.walletAddresses q hh qs k x s ↔
      (initial k qs x s = true ∧ a = init x) ∨
      ∃ j : Slot q, (Query.update x (j.val+1) ∈ front ∧ cut q k qs x s ≤ j.val+1) ∧
        a = focus j ⟨0,hh⟩ := by
  rw [Scan.mem_walletAddresses, initial, decide_eq_true_eq]
  refine or_congr_right (exists_congr fun j ↦ and_congr ?_ eq_comm)
  have small : j.val+1 ≤ q+1 := j.isLt
  rw [cut_iff (Nat.succ_pos _) small]
  constructor
  · rintro ⟨mem,up,kept⟩
    exact ⟨(atLeak.sent_iff (Nat.succ_pos _) up).mpr (atLeak.inside _ mem), kept⟩
  · rintro ⟨up,kept⟩
    exact ⟨atLeak.owned _ up (Nat.succ_pos _), atLeak.update_iff.mpr (.inl up),kept⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing.CutLabel

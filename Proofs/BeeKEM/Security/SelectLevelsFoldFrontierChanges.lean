module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierFull

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset TracePlan Online
open Participation (blind mem_blind)

variable {m q h k : Nat} {p : 0 < h} {i : Slot q}
    {s : View} {t : Transcript (User m)} {M : Mask m q}

open Accounting

variable {P : Suite} {v : BeeKEM.Sample (User m) P} {d j l : Nat} {a b : User m}

def issuedOps (t : Transcript (User m)) : View :=
  ((Roster.events t.log).map Prod.fst).toFinset.erase 0

def edits (t : Transcript (User m)) := changesAt t (issuedOps t)

theorem ops_eq (log : Roster.Aligned v t.dag t.log) : issuedOps t = v.seen := by
  ext j
  simp only [issuedOps,mem_erase,List.mem_toFinset,List.mem_map,Prod.exists]
  constructor
  · rintro ⟨ne,_,e,mem,rfl⟩
    exact ((log.records _ (Nat.pos_of_ne_zero ne) _).mp mem).1
  intro yes
  have pos := log.positive _ yes
  exact ⟨pos.ne',j,_,(log.records j pos _).mpr ⟨yes,rfl⟩,rfl⟩

theorem edits_eq (log : Roster.Aligned v t.dag t.log) :
    edits t = changes v v.seen := by
  rw [edits,ops_eq log]
  ext j
  by_cases hit : j ∈ v.seen
  · rw [changesAt,mem_union,invited,removed_at,changes,mem_filter,rotates_eq log hit,
      joins,leaves,rotates,log.event hit]
    cases v.ops j <;> simp [Roster.erase,hit]
  simp [changesAt,changes,invitations,removals,hit]

theorem in_ops (run : Replay.RealLog q p k t) (up : IsUpdate t.log (i.val+1)) :
    t.dag.atEvent (i.val+1) ⊆ issuedOps t := by
  obtain ⟨_,w,log,_,_⟩ := sample run up
  obtain ⟨_,yes⟩ := up
  rw [ops_eq log,← log.graph]
  exact w.net.dag.event_subset w.closed (update_of_log log (Nat.succ_pos _) yes).1

variable (run : Replay.RealLog q p k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem invites : invitations t (t.dag.atEvent (i.val+1)) ⊆ edits t := by
  intro j hj
  obtain ⟨seen,on⟩ := invited.mp hj
  exact mem_union_left _ (invited.mpr ⟨in_ops run up seen,on⟩)

theorem missed_changes (no : ¬ SeesPeers i t) : 3 ≤ (edits t).card := by
  obtain ⟨j,seen,b,del⟩ := past_removal no
  have many := (peer_gap run up no).1.trans (people_adds i t)
  have on : j ∈ edits t := mem_union_right _ (removed_at.mpr
    ⟨in_ops run up (mem_insert_of_mem seen),b,del⟩)
  have out : j ∉ invitations t (t.dag.atEvent (i.val+1)) := by
    simp [invitations,leave_no_join del]
  have sz := card_le_card (insert_subset on (invites run up))
  rw [card_insert_of_notMem out] at sz
  exact many.trans sz

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

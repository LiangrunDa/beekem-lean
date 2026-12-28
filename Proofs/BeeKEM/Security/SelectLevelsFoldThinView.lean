module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAxisResult

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

open Neighborhood (Coord)
open Online

theorem change_in : changesAt t s ⊆ s :=
  union_subset (filter_subset ..) (filter_subset ..)

theorem update_out {u : User m} (sent : Roster.eventAt t.log j = some (.update u)) :
    j ∉ changesAt t s := by
  intro mem
  rcases mem_union.mp mem with add|del
  · obtain ⟨_,_,join⟩ := invited.mp add
    rw [no_join sent] at join
    contradiction
  obtain ⟨_,_,gone⟩ := removed_at.mp del
  simp [leaves,sent] at gone

theorem structural (log : Roster.Aligned v t.dag t.log) (sub : s ⊆ v.seen) :
    changes v s ⊆ changesAt t s := by
  intro d hd
  obtain ⟨mem,old⟩ := mem_filter.mp hd
  have intro_add (x : User m) (join : (v.net.msg d).Adds x) : d ∈ changesAt t s :=
    mem_union_left _ (invited.mpr ⟨mem,x,(joins_iff log (sub mem)).mp join⟩)
  have intro_del (x : User m) (del : (v.net.msg d).Removes x) : d ∈ changesAt t s :=
    mem_union_right _ (removed_at.mpr ⟨mem,x,(leaves_iff log (sub mem)).mp del⟩)
  cases action : v.net.msg d with
  | add x _ => exact intro_add x (by rw [action]; rfl)
  | remove x _ => exact intro_del x (by rw [action]; rfl)
  | update => simp [Network.isUpdate,action] at old

theorem update_event (log : Roster.Aligned v t.dag t.log)
    (pos : 0 < j) (up : Query.update b j ∈ t.log) :
    Roster.eventAt t.log j = some (.update b) := by
  obtain ⟨hj,τ,sent⟩ := update_of_log log pos up
  rw [log.event hj,sent]
  rfl

theorem other_count (seen : j ∈ s) (ne : j ≠ i.val+1)
    (sent : Roster.eventAt t.log j = some (.update b)) {u : User m}
    (top : Roster.eventAt t.log (i.val+1) = some (.update u)) :
    (changesAt t s).card+1 ≤ (s.erase (i.val+1)).card := by
  have sub : insert j (changesAt t s) ⊆ s.erase (i.val+1) := by
    refine insert_subset (mem_erase.mpr ⟨ne,seen⟩) fun d hd ↦ mem_erase.mpr ⟨?_,change_in hd⟩
    rintro rfl
    exact update_out top hd
  rw [← card_insert_of_notMem (update_out sent)]
  exact card_le_card sub

def thin (i : Slot q) (t : Transcript (User m)) (s : View) :=
  (invitations t s).card ≤ 1 ∨ (changesAt t s).card ≤ 2 ∨ (s.erase (i.val+1)).card ≤ 3

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

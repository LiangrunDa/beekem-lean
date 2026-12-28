module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMemberBound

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

def adds (i : Slot q) (t : Transcript (User m)) :=
  (invitations t (t.dag.atEvent (i.val+1))).card

def changesAt (t : Transcript (User m)) (s : View) :=
  invitations t s ∪ removals t s

theorem people_adds (i : Slot q) (t : Transcript (User m)) :
    (people i t).card ≤ adds i t + 1 := by
  let s := t.dag.atEvent (i.val+1)
  have sub : (people i t).image some ⊆
      insert (Roster.creator t.dag t.log (i.val+1)) ((invitations t s).image (joins t)) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    rcases (mem_filter.mp hx).2 with eq|add
    · exact mem_insert.mpr (.inl eq.symm)
    obtain ⟨j,hj,atj⟩ := mem_image.mp add
    exact mem_insert_of_mem (mem_image.mpr ⟨j,invited.mpr ⟨hj,x,atj⟩,atj⟩)
  rw [← card_image_of_injective (people i t) (show Function.Injective some from
    fun _ _ ↦ Option.some.inj)]
  exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1))

theorem omitted_change : Subview.omissions i t ⊆ changesAt t (t.dag.atEvent (i.val+1)) := by
  intro c hc
  obtain ⟨_,_,_,_,_,_,_,seen,_,_,_,change,_⟩ := Subview.mem_omissions.mp hc
  rcases change with del|⟨_,_,_,_,b,join,_⟩
  · exact mem_union_right _ (removed_at.mpr ⟨seen,del⟩)
  exact mem_union_left _ (invited.mpr ⟨seen,b,join⟩)

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem removals_le :
    (removals t (t.dag.atEvent (i.val+1))).card ≤ (adds i t + 1) * ((people i t).card-1) := by
  obtain ⟨_,w,log,auth,_⟩ := sample run up
  obtain ⟨_,hit⟩ := up
  have mem := (update_of_log log (Nat.succ_pos _) hit).1
  have le := removal_bound log (w.net.dag.event_subset w.closed mem)
    (people_within log mem) auth (w.net.dag.event_closed _)
  rw [log.graph] at le
  exact le

theorem changes_le {w d : Nat} (width : (people i t).card ≤ w+1) (few : adds i t ≤ d) :
    (changesAt t (t.dag.atEvent (i.val+1))).card ≤ d + (d+1)*w :=
  (card_union_le ..).trans (Nat.add_le_add few ((removals_le run up).trans
    (Nat.mul_le_mul (Nat.succ_le_succ few) (Nat.sub_le_iff_le_add.mpr width))))

theorem omission_bound {d : Nat} (few : adds i t ≤ d) :
    (Subview.omissions i t).card ≤ d + (d+1)*d :=
  (card_le_card omitted_change).trans (changes_le run up
    ((people_adds i t).trans (Nat.succ_le_succ few)) few)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

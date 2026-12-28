module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Activity

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Ranked (adds)
open LeafChoice (blocked)
open Participation (authors silent)
open TracePlan (required)

variable {i j : Slot q} {hh : 0 < h} {k r : Nat} {t : Transcript (User m)}

def earlier (i : Slot q) (t : Transcript (User m)) :=
  (Scan.updates t.log).toFinset.filter fun e ↦ 0 < e.2 ∧ e.2 < i.val+1

theorem mem_earlier {b : User m} {e : Nat} :
    (b,e) ∈ earlier i t ↔ Query.update b e ∈ t.log ∧ 0 < e ∧ e < i.val+1 := by
  simp only [earlier,mem_filter,List.mem_toFinset,Scan.mem_updates]

theorem rows (i : Slot q) (t : Transcript (User m)) :
    (touched i t.log).toRight =
      (earlier i t).image fun e ↦ Repeated.slot q e.2 := by
  ext j
  rw [mem_toRight,Cover.mem_touched,mem_image]
  constructor
  · rintro ⟨p,old,eq⟩
    cases p with
    | create x op => cases op <;> simp [Cover.entry] at eq
    | add => rw [Cover.entry] at eq; split at eq <;> simp at eq
    | update x op =>
      rw [Cover.entry] at eq
      split at eq
      next ok => exact ⟨(x,op),mem_earlier.mpr ⟨old,ok⟩,Sum.inr.inj (Option.some.inj eq)⟩
      contradiction
    | _ => simp [Cover.entry] at eq
  rintro ⟨⟨x,e⟩,mem,rfl⟩
  obtain ⟨up,bounds⟩ := mem_earlier.mp mem
  exact ⟨_,up,by simp [Cover.entry,bounds]⟩

theorem row_count (i : Slot q) (t : Transcript (User m)) :
    (touched i t.log).toRight.card ≤ (earlier i t).card := by
  rw [rows]
  exact card_image_le

theorem author_count (log : Timing.Actual t.dag t.log)
    (up : IsUpdate t.log (i.val+1)) :
    (authors i t).card ≤ (earlier i t).card + 1 := by
  obtain ⟨x,hx⟩ := up
  have sub : authors i t ⊆ insert x ((earlier i t).image Prod.fst) := by
    intro b mem
    obtain ⟨o,atEvent,asked⟩ := Participation.mem_authors.mp mem
    rcases mem_insert.mp atEvent with rfl|old
    · exact mem_insert.mpr (.inl (log.unique _ (Nat.succ_pos _) b x asked hx))
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨(b,o),mem_earlier.mpr
      ⟨asked,log.past _ (Nat.succ_pos _) ⟨x,hx⟩ _ old,t.dag.ranked old⟩,rfl⟩))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

theorem blocked_count (log : Timing.EntryLog t.dag t.log)
    (hit : Screen.Accept k i.val t) (pos : 0 < k) (once : TracePlan.SingleEntry t) :
    (blocked k t).card ≤ (earlier i t).card + 1 + (silent i t).card :=
  (Participation.blocked_card log hit pos once).trans
    (Nat.add_le_add_right (author_count log.toActual hit.2.2) _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Activity

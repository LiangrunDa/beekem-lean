module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open TracePlan
open Timing (counter Positive EntryLog)
open Turns (atSlot restart visible)

namespace Renewal

variable {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k w : Nat}
    {s v : View} {b : User m} {e d : Nat}

noncomputable def earlier (t : Transcript (User m)) (b : User m) (s : View) : View :=
  (Security.rotations t.log s b).filter (· ≤ Scan.lastAdd t.log s b)

theorem mem_earlier : e ∈ earlier t b s ↔
    e ∈ s ∧ Query.update b e ∈ t.log ∧ e ≤ Scan.lastAdd t.log s b := by
  rw [earlier,mem_filter,mem_rotations,and_assoc]

theorem earlier_card (t : Transcript (User m)) (b : User m) (s : View) :
    (earlier t b s).card = restart t s b := by
  have sum := card_filter_add_card_filter_not (s := Security.rotations t.log s b)
    (fun j ↦ Scan.lastAdd t.log s b < j)
  simp only [not_lt] at sum
  rw [restart,Timing.counter_eq,Scan.later_eq,earlier]
  omega

def Missing (t : Transcript (User m)) (b : User m) (s v : View) : Prop :=
  ∃ e ∈ earlier t b s, e ∉ v

theorem missing_card (log : EntryLog t.dag t.log)
    (left : Positive t.dag s) (right : Positive t.dag v) :
    (earlier t b s \ v).card = restart t s b - counter t.log v b := by
  by_cases yes : Missing t b s v
  · obtain ⟨j,hj,out⟩ := yes
    obtain ⟨seen,rot,le⟩ := mem_earlier.mp hj
    have sub : Security.rotations t.log v b ⊆ earlier t b s := by
      intro l hl
      obtain ⟨mem,up⟩ := mem_rotations.mp hl
      have lt : l < j := lt_of_not_ge fun h ↦ out (log.prefix right mem up (left.pos j seen) rot h)
      exact mem_earlier.mpr ⟨log.prefix left seen rot (right.pos l mem) up lt.le,up,lt.le.trans le⟩
    have eq : earlier t b s \ v = earlier t b s \ Security.rotations t.log v b := by
      ext e
      simp only [mem_sdiff,mem_earlier,mem_rotations]
      tauto
    rw [eq,card_sdiff_of_subset sub,earlier_card,Timing.counter_eq]
  have sub : earlier t b s ⊆ v := fun j hj ↦ by_contra fun out ↦ yes ⟨j,hj,out⟩
  have size : restart t s b ≤ counter t.log v b := by
    rw [← earlier_card,Timing.counter_eq]
    apply card_le_card
    exact fun j hj ↦ mem_rotations.mpr ⟨sub hj,(mem_earlier.mp hj).2.1⟩
  rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty,Nat.sub_eq_zero_of_le size]

theorem missing_iff (log : EntryLog t.dag t.log)
    (left : Positive t.dag s) (right : Positive t.dag v) :
    Missing t b s v ↔ counter t.log v b < restart t s b := by
  have eq : 0 < restart t s b - counter t.log v b ↔ counter t.log v b < restart t s b := by omega
  rw [← eq,← missing_card log left right,card_pos]
  simp only [Finset.Nonempty,Missing,mem_sdiff]

theorem before_iff (pos : Positive t.dag s) :
    Timing.JoinsBefore t.dag t.log d s b ↔ ¬ Missing t b s (t.dag.atEvent d) := by
  constructor
  · rintro yes ⟨j,hj,out⟩
    obtain ⟨mem,rot,le⟩ := mem_earlier.mp hj
    exact le.not_gt ((Scan.lastAdd_lt (pos.pos j mem)).mpr (yes _ mem rot out))
  intro no j mem rot out
  exact (Scan.lastAdd_lt (pos.pos j mem)).mp (lt_of_not_ge fun le ↦
    no ⟨j,mem_earlier.mpr ⟨mem,rot,le⟩,out⟩)

end Renewal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

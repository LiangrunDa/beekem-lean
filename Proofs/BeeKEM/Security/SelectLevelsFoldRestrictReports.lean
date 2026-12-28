module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRestrictExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (Chart)
open Turns (demand mem_demand want bans mem_bans atSlot segment)
open TracePlan (required)
open Timing (counter)

variable {m q h k R r l : Nat} {hh : 0 < h} {i j : Slot q}
    {t : Transcript (User m)} {s : View} {b : User m} {M : Mask m q}
    {C : Word m q R}

def touches (M : Mask m q) (k : Nat) (t : Transcript (User m)) (b : User m) (s : View) :=
  (segment k t s b ∩ demand M t b).Nonempty

instance decidableTouches (M : Mask m q) (k : Nat) (t : Transcript (User m))
    (b : User m) (s : View) : Decidable (touches M k t b s) := by
  unfold touches
  infer_instance

def reports (M : Mask m q) (k : Nat) (t : Transcript (User m)) :=
  (Exposure.reports t).filter fun p ↦ touches M k t p.1 p.2

theorem mem_reports :
    (b,s) ∈ reports M k t ↔ Query.compromise b s ∈ t.log ∧ touches M k t b s := by
  simp only [reports,Exposure.reports,mem_filter,List.mem_toFinset,Scan.mem_leaks]

def counters (M : Mask m q) (k : Nat) (t : Transcript (User m)) :=
  (reports M k t).image fun p ↦ (p.1,counter t.log p.2 p.1)

theorem counters_le :
    (counters M k t).card ≤ (RunBook.counters t).card :=
  card_le_card (image_mono (fun p : User m × View ↦ (p.1,counter t.log p.2 p.1)) (filter_subset ..))

theorem counters_reports : (counters M k t).card ≤ (reports M k t).card := card_image_le

theorem witness (mem : r ∈ blocked M k t b) :
    ∃ s, Query.compromise b s ∈ t.log ∧ r ∈ segment k t s b ∧
      (b,counter t.log s b) ∈ counters M k t := by
  obtain ⟨ban,take⟩ := mem_inter.mp mem
  obtain ⟨s,leak,bad⟩ := mem_bans.mp ban
  refine ⟨s,leak,bad,mem_image.mpr ⟨(b,s),mem_reports.mpr ⟨leak,?_⟩,rfl⟩⟩
  exact ⟨r,mem_inter.mpr ⟨bad,take⟩⟩

theorem price_counters (M : Mask m q) (full : Online.Cuts.Full hh k i t)
    (run : Replay.RealLog q hh k t) :
    price M hh k i t ≤ (counters M k t).card := by
  let V := want hh i t
  let D := blocked M k t
  have free := (Turns.outside_iff run.log).mp ((TracePlan.full_iff hh).mp full).2
  have sub : keys V D ⊆ (counters M k t).image (invoice V D) := by
    rintro ⟨b,l⟩ mem
    have job := mem_keys.mp mem
    unfold jobs at job
    split at job
    · rename_i ne
      obtain ⟨r,hr,rfl⟩ := mem_image.mp job
      obtain ⟨hr,pos,_⟩ := mem_filter.mp hr
      obtain ⟨s,leak,bad,seen⟩ := witness hr
      refine mem_image.mpr ⟨_,seen,?_⟩
      simp only [invoice,ite_eq_left ne,Prod.mk.injEq,true_and]
      exact same_snapshot (free b) leak pos bad
    rename_i empty
    obtain ⟨r,hr,rfl⟩ := mem_image.mp job
    obtain ⟨_,_,_,seen⟩ := witness hr
    exact mem_image.mpr ⟨_,seen,by simp only [invoice,ite_eq_right empty]⟩
  exact (card_le_card sub).trans card_image_le

theorem no_report (run : Replay.RealLog q hh k t) :
    reports M k t = ∅ ↔ M.OutsideWallet t.log k := by
  rw [Turns.outside_iff run.log]
  constructor
  · intro empty b
    refine disjoint_left.mpr fun r yes ban ↦ ?_
    obtain ⟨s,leak,bad⟩ := mem_bans.mp ban
    exact notMem_empty (b,s) (empty ▸ mem_reports.mpr
      ⟨leak,⟨r,mem_inter.mpr ⟨bad,yes⟩⟩⟩)
  intro free
  apply eq_empty_of_forall_notMem
  rintro ⟨b,s⟩ mem
  obtain ⟨leak,r,hr⟩ := mem_reports.mp mem
  exact disjoint_left.mp (free b) (mem_inter.mp hr).2
    (mem_bans.mpr ⟨s,leak,(mem_inter.mp hr).1⟩)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction

module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan

namespace Subview

variable {i j l : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k : Nat}
    {a : Coord m q} {x b : User m} {c e d r w n : Nat}

open Proximity Proximity.Bands

variable {v : BeeKEM.Sample (User m) P} {s z : View} {e f a' : Nat}

open Proximity.Departures (TogetherIn)

noncomputable def warnings (i : Slot q) (t : Transcript (User m)) : View :=
  (alerts i t).image Prod.fst

theorem warning_iff : e ∈ warnings i t ↔ ∃ y, Alert i t e y := by
  rw [warnings,mem_image]
  constructor
  · rintro ⟨⟨j,y⟩,on,rfl⟩
    exact ⟨y,mem_alerts.mp on⟩
  rintro ⟨y,alarm⟩
  exact ⟨(e,y),mem_alerts.mpr alarm,rfl⟩

theorem warning_mem (he : e ∈ warnings i t) : e ∈ t.dag.atEvent (i.val+1) := by
  obtain ⟨_,alarm⟩ := warning_iff.mp he
  exact alarm.1

theorem warnings_mono (seen : j.val+1 ∈ t.dag.atEvent (i.val+1)) :
    warnings j t ⊆ warnings i t := by
  intro e h
  have sub := t.dag.event_subset (t.dag.event_closed _) seen
  obtain ⟨b,he,u,up,ne,active,a,ha,lt,add,del,ch,aff,no⟩ := warning_iff.mp h
  refine warning_iff.mpr ⟨b,sub he,u,up,ne,active,a,sub ha,lt,add,del,?_,aff,no⟩
  rcases ch with rem|⟨c,hc,rest⟩
  · exact .inl rem
  exact .inr ⟨c,sub hc,rest⟩

theorem warning_update (he : e ∈ warnings i t) : rotates t e = true := by
  obtain ⟨_,_,u,sent,_⟩ := warning_iff.mp he
  rw [rotates,sent]

theorem warning_witness (he : e ∈ warnings i t) :
    ∃ c ∈ departures i t, TogetherIn t.dag (t.dag.atEvent (i.val+1)) c e := by
  have up := warning_update he
  obtain ⟨_,mem,_,_,_,_,a,ha,lt,_,_,ch,_,no⟩ := warning_iff.mp he
  obtain ⟨s,bar,late⟩ := Bands.locate t.dag mem
  have same := Bands.concurrent bar late ha lt no
  rcases ch with ⟨y,rem⟩|⟨c,hc,ac,ce,y,add,rem⟩
  · exact ⟨a,departures_iff.mpr ⟨ha,y,rem,e,mem,up,lt,.inl no⟩,s,bar.sub,same,late⟩
  exact ⟨c,departures_iff.mpr ⟨hc,y,rem,e,mem,up,ce,.inr ⟨a,ha,ac,add,no⟩⟩,
    s,bar.sub,Bands.between bar late same hc ac ce,late⟩

noncomputable def relevant (i : Slot q) (t : Transcript (User m)) : View := by
  classical
  exact (departures i t).filter fun c ↦
    ∃ j ∈ warnings i t, TogetherIn t.dag (t.dag.atEvent (i.val+1)) c j

theorem relevant_sub : relevant i t ⊆ departures i t := by
  classical
  exact filter_subset ..

def LocalSize (i : Slot q) (t : Transcript (User m)) (w : Nat) : Prop :=
  ∀ s, Barrier t.dag s (t.dag.atEvent (i.val+1)) → ∀ j ∈ t.dag.batch s, j ∈ warnings i t →
    (cohort i t s).card ≤ w+1

theorem relevant_iff : c ∈ relevant i t ↔ c ∈ departures i t ∧
    ∃ j ∈ warnings i t, TogetherIn t.dag (t.dag.atEvent (i.val+1)) c j := by
  classical
  rw [relevant,mem_filter]

theorem relevant_empty : relevant i t = ∅ ↔ LocalPeers i t := by
  constructor
  · intro empty b
    rw [sees_member_alert]
    intro j alarm
    have flag := warning_iff.mpr ⟨b,alarm⟩
    obtain ⟨c,hc,pair⟩ := warning_witness flag
    exact notMem_empty _ (empty ▸ relevant_iff.mpr ⟨hc,j,flag,pair⟩)
  intro ok
  apply eq_empty_of_forall_notMem
  intro c hc
  obtain ⟨_,j,hj,_⟩ := relevant_iff.mp hc
  obtain ⟨y,alarm⟩ := warning_iff.mp hj
  exact (sees_member_alert.mp (ok y) _) alarm

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

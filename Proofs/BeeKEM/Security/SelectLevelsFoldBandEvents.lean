module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace Threshold

open Subview
open Cuts (Full price)
open TracePlan (InitialClear extra roster members people)
open Common.Pack (Labeling)

variable (d : Target.Selectors m q)

variable (w n : Nat)

def boundedBands : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → InitialClear k i t → Limits i t w n

def pairedBands : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → InitialClear k i t →
    PairBatches i t ∧ (members i t).card ≤ w+1

def clearBands : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → InitialClear k i t ∧
    (Subview.check k i t = ∅ ∧ Limits i t w n)

def clearPairs : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → InitialClear k i t ∧
    PairBatches i t ∧ (members i t).card ≤ w+1

theorem bands_of_departures :
    RealSub q (boundedDepartures d w n) (boundedBands d w n) := by
  intro z k _ _ t run bound hit clear
  obtain ⟨size,few⟩ := bound hit clear
  exact limits_people run hit.2.2 size few

theorem bands_of_pairs : RealSub q (pairedBands d w) (boundedBands d w n) := by
  intro z k _ _ t run bound hit clear
  obtain ⟨few,size⟩ := bound hit clear
  exact limits_pair run hit.2.2 few size

theorem between_bands :
    BetweenEvents q (overdue d) (rest d (seats q (bandQuota w n)))
      (exceptFor (boundedBands d w n)) := by
  intro z k pos _ t run
  rw [overdue_iff d pos run]
  refine ⟨fun ⟨hit,no⟩ ↦ ⟨hit,fun good ↦ no good.1⟩,?_⟩
  rintro ⟨hit,bad⟩
  by_cases full : Full (Varying.positive q z) k (d z).2.2.1 t
  · right
    intro bound
    have ok := (Subview.check_iff run hit).mp full
    exact bad ((bands_light run hit (bound hit ok.1)).mpr ok)
  exact .inl ⟨hit,full⟩

theorem between_pairs :
    BetweenEvents q (initialHit d) (rest d (seats q w)) (exceptFor (pairedBands d w)) := by
  intro z k pos le t run
  refine ⟨(between_initial d _ z k pos le t run).1,?_⟩
  rintro ⟨hit,bad⟩
  by_cases clear : InitialClear k (d z).2.2.1 t
  · right
    intro bound
    obtain ⟨few,size⟩ := bound hit clear
    exact bad ((Subview.pair_light run hit few size).mpr clear)
  exact .inl ⟨hit,clear⟩

theorem bands_safe : RealSub q (clearBands d w n) (safe d (seats q (bandQuota w n))) := by
  intro z k _ _ t run ok hit
  obtain ⟨clear,empty,bound⟩ := ok hit
  exact (light_of_empty run hit (estimate_bands run hit.2.2 bound) empty).mpr clear

theorem pairs_safe : RealSub q (clearPairs d w) (safe d (seats q w)) := by
  intro z k _ _ t run ok hit
  obtain ⟨clear,few,size⟩ := ok hit
  exact (Subview.pair_light run hit few size).mpr clear

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

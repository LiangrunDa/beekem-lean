module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartPrice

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
open TracePlan (InitialClear extra roster people)
open Common.Pack (Labeling)

variable (d : Target.Selectors m q)

def scopeFailure (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t ∧ InitialClear k i t ∧
    ((Subview.check k i t).Nonempty ∨ L z < estimate k i t)

def scopeOK (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → InitialClear k i t ∧ Subview.check k i t = ∅ ∧ estimate k i t ≤ L z

theorem scope_failed (L : Nat → Nat) : RealSub q (scopeFailure d L) (failedViews d L) := by
  intro z k _ _ t _ bad
  obtain ⟨hit,clear,reject|high⟩ := bad
  · exact ⟨hit,clear,.inl (reject.mono check_stop)⟩
  exact ⟨hit,clear,.inr fun good ↦ high.not_ge good.estimate_le⟩

theorem between_scope (L : Nat → Nat) :
    BetweenEvents q (initialHit d) (rest d L) (scopeFailure d L) := by
  intro z k pos le t run
  refine ⟨(between_initial d L z k pos le t run).1,?_⟩
  rintro ⟨hit,bad⟩
  by_cases clear : InitialClear k (d z).2.2.1 t
  · refine .inr ⟨hit,clear,?_⟩
    rcases Finset.eq_empty_or_nonempty (Subview.check k (d z).2.2.1 t) with empty|some
    · exact .inr (lt_of_not_ge fun le ↦ bad ((light_of_empty run hit le empty).mpr clear))
    exact .inl some
  exact .inl ⟨hit,clear⟩

theorem scope_safe (L : Nat → Nat) : RealSub q (scopeOK d L) (safe d L) := by
  intro z k _ _ t run ok hit
  obtain ⟨clear,empty,paid⟩ := ok hit
  exact (light_of_empty run hit paid empty).mpr clear

variable (w n : Nat)

def boundedDepartures : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → InitialClear k i t →
    (people i t).card ≤ w+1 ∧ (departures i t).card ≤ n

theorem between_departures :
    BetweenEvents q (overdue d) (rest d (seats q (quota w n)))
      (exceptFor (boundedDepartures d w n)) := by
  intro z k pos _ t run
  rw [overdue_iff d pos run]
  refine ⟨fun ⟨hit,no⟩ ↦ ⟨hit,fun good ↦ no good.1⟩,?_⟩
  rintro ⟨hit,bad⟩
  by_cases full : Full (Varying.positive q z) k (d z).2.2.1 t
  · right
    intro bound
    obtain ⟨size,few⟩ := bound hit ((Subview.check_iff run hit).mp full).1
    exact bad ⟨full,(price_estimate run hit full).trans (estimate_quota run hit.2.2 size few)⟩
  exact .inl ⟨hit,full⟩

def clearDepartures : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → InitialClear k i t ∧ Subview.check k i t = ∅ ∧
    (people i t).card ≤ w+1 ∧ (departures i t).card ≤ n

theorem departures_safe : RealSub q (clearDepartures d w n) (safe d (seats q (quota w n))) := by
  intro z k pos le t run ok
  apply scope_safe d _ z k pos le t run
  intro hit
  obtain ⟨clear,empty,size,few⟩ := ok hit
  exact ⟨clear,empty,estimate_quota run hit.2.2 size few⟩

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

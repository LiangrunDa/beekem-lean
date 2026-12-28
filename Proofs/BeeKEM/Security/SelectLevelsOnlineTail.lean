module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineSegment

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

variable {a : Nat} {r : Transcript (User m)} {g g' : DAG}

structure Later (a : Nat) (g : DAG) (t : Transcript (User m)) : Prop where
  past : ∀ j ≤ a, t.dag.past j = g.past j
  search : ∀ p : Entry m → Bool, (∀ e, p e = true → 0 < e.1 ∧ e.1 ≤ a) →
    (Roster.events t.log).find? p = none

variable {req : Request (User m)} {f f' : Public.Frame (User m) P}

theorem Later.record (tail : Later a g t) (same : ∀ j ≤ a, g.past j = g'.past j)
    (out : ∀ e, Roster.item (req.record f) = some e → e.1 = 0 ∨ a < e.1) :
    Later a g' (t.record req f) := by
  refine ⟨fun j le ↦ (tail.past j le).trans (same _ le),?_⟩
  intro p hp
  have no := tail.search p hp
  simp only [Transcript.record,Roster.events,List.filterMap_cons]
  cases hit : Roster.item (req.record f) with
  | none => exact no
  | some e =>
    have miss : ¬ p e = true := by
      intro yes
      rcases out e hit with z | lt
      · exact (hp _ yes).1.ne' z
      exact lt.not_ge (hp _ yes).2
    simp only [List.find?_cons,Bool.eq_false_iff.mpr miss]
    exact no

theorem Segment.record (eq : Segment a t r)
    (low : ∀ e, Roster.item (req.record f) = some e → e.1 ≤ a) :
    Segment a (t.record req f) (r.record req f) := by
  have head := eq.head
  have bound := eq.bound
  unfold first Roster.events at head bound
  refine ⟨?_,?_,eq.past,?_⟩
  · simp only [first,Transcript.record,Roster.events,List.filterMap_cons]
    cases Roster.item (req.record f) <;> simp only [List.find?_cons,head]
  · simp only [first,Transcript.record,Roster.events,List.filterMap_cons]
    cases hit : Roster.item (req.record f) with
    | none => exact bound
    | some e =>
      simp only [List.find?_cons]
      split
      · rintro z hz
        exact Option.some.inj hz ▸ low e hit
      exact bound
  · intro p hp
    have same := eq.search p hp
    unfold Roster.events at same
    simp only [Transcript.record,Roster.events,List.filterMap_cons]
    cases Roster.item (req.record f) <;> simp only [List.find?_cons,same]

theorem Segment.finish (left : Later a g t) (right : Later a g r)
    (pos : 0 < a) (hit : ∃ e, Roster.item (req.record f) = some (a,e))
    (common : req.record f = req.record f') :
    Segment a (t.record req f) (r.record req f') := by
  obtain ⟨e,found⟩ := hit
  refine ⟨?_,?_,fun j le ↦ (left.past j le).trans (right.past j le).symm,?_⟩
  · simp only [first,Transcript.record,← common,Roster.events,List.filterMap_cons,found,
      List.find?_cons,decide_eq_true pos]
  · simp only [first,Transcript.record,Roster.events,List.filterMap_cons,found,
      List.find?_cons,decide_eq_true pos]
    rintro z hz
    exact Option.some.inj hz ▸ le_rfl
  · intro p hp
    have l := left.search p hp
    have r' := right.search p hp
    unfold Roster.events at l r'
    simp only [Transcript.record,← common,Roster.events,List.filterMap_cons,found,
      List.find?_cons,l,r']

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

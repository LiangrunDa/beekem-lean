module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsCounts

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Timing (counter Checkpoint EntryLog Witness InOrder)
open TracePlan (required CheckedOld)
open Lineage (AllPCS)

variable {i j l : Slot q} {hh : 0 < h} {k r u : Nat} {t : Transcript (User m)}
    {b : User m} {s : View}

def lit (t : Transcript (User m)) (b : User m) (u : Nat) :=
  ∃ s, Query.compromise b s ∈ t.log ∧ visible t s ∧ counter t.log s b = u

def shield (t : Transcript (User m)) (b : User m) (r u : Nat) :=
  ∃ d, Checkpoint t.log d ∧ r ≤ counter t.log (t.dag.atEvent d) b ∧
    counter t.log (t.dag.atEvent d) b ≤ u

def hole (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ∃ b u r, lit t b u ∧ u < atSlot t i b ∧ r ∈ want hh i t b ∧
    r ≤ u ∧ u < r+k ∧ ¬ shield t b r u

theorem shield_gap (log : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (mem : lit t b u) (block : shield t b r u) : r+k ≤ u := by
  obtain ⟨s,leak,seen,rfl⟩ := mem
  obtain ⟨d,point,low,high⟩ := block
  exact (Nat.add_le_add_right low k).trans
    ((point.gap log safe leak seen).resolve_left high.not_gt)

theorem no_shield (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (live : lit t b u) (need : r ∈ want hh i t b) (lt : u < r+k) :
    u < atSlot t i b ∧ ¬ shield t b r u := by
  have absent : ¬ shield t b r u :=
    fun block ↦ lt.not_ge (shield_gap run.log hit.1.1 live block)
  exact ⟨lt_of_not_ge fun high ↦ absent
    ⟨_,checkpoint hit,want_le run hit.2.2 need,high⟩,absent⟩

theorem checked_holes (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) (order : ordered t) :
    CheckedOld hh k i t ↔ ¬ TracePlan.Unrotated hh i t ∧ ¬ hole hh k i t := by
  rw [gaps run.log hit order]
  constructor
  · intro ok
    constructor
    · rintro ⟨b,s,leak,on,none⟩
      have live : 0 ∈ counts t b := mem_counts.mpr ⟨_,leak,zero_of_blind none⟩
      have gap := ok b 0 live 0 (mem_want.mpr (.inl ⟨on,rfl⟩))
      exact (show ¬ Timing.Gap k 0 0 by unfold Timing.Gap; omega) gap
    rintro ⟨b,u,r,⟨s,leak,_,eq⟩,_,need,le,lt,_⟩
    exact (ok b u (mem_counts.mpr ⟨s,leak,eq⟩) r need).elim le.not_gt lt.not_ge
  rintro ⟨ready,clear⟩ b u mem r need
  obtain ⟨s,leak,rfl⟩ := mem_counts.mp mem
  by_contra bad
  obtain ⟨le,lt⟩ := (show r ≤ counter t.log s b ∧ counter t.log s b < r+k by
    unfold Timing.Gap at bad
    omega)
  by_cases yes : visible t s
  · have live : lit t b (counter t.log s b) := ⟨s,leak,yes,rfl⟩
    obtain ⟨low,none⟩ := no_shield run hit live need lt
    exact clear ⟨b,_,r,live,low,need,le,lt,none⟩
  rw [zero_of_blind yes] at le
  obtain rfl := Nat.eq_zero_of_le_zero le
  exact ready ⟨b,s,leak,Names.mem_mandatory.mp (zero_want.mp need),yes⟩

def covered (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  ∀ b u, lit t b u → u < atSlot t i b → ∀ r ∈ want hh i t b, r ≤ u → shield t b r u

theorem covered_free (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) (order : ordered t) (ready : ¬ TracePlan.Unrotated hh i t)
    (ok : covered hh i t) : CheckedOld hh k i t := by
  refine (checked_holes run hit pos order).mpr ⟨ready,?_⟩
  rintro ⟨b,u,r,live,lt,mem,le,_,none⟩
  exact none (ok b u live lt r mem le)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns

module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRenewShared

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

theorem different (run : Replay.RealLog q hh k t) (pos : 0 < e)
    (rot : Query.update b e ∈ t.log) {a : User m} (add : Query.add a b e ∈ t.log) : False := by
  cases run with
  | mk K f g x y w B limit room inj =>
    have log := Roster.aligned_derived (generate m q h hh K f) k (x,y) w B g
    obtain ⟨_,τ,sent⟩ := update_of_log log pos rot
    obtain ⟨_,eq⟩ := (log.records _ pos _).mp (Roster.add_log.mpr add)
    simp [sent,Roster.erase] at eq

theorem missing_pair (run : Replay.RealLog q hh k t) (pos : Positive t.dag s) :
    Missing t b s v ↔
      ∃ j ∈ s, Query.update b j ∈ t.log ∧ j ∉ v ∧
        ∃ l ∈ s, j < l ∧ ∃ a, Query.add a b l ∈ t.log := by
  constructor
  · rintro ⟨j,hj,out⟩
    obtain ⟨seen,rot,le⟩ := mem_earlier.mp hj
    have jp := pos.pos j seen
    obtain ⟨hr,a,add⟩ := Scan.mem_added.mp (Turns.last_added (jp.trans_le le))
    exact ⟨j,seen,rot,out,_,hr,lt_of_le_of_ne le (fun eq ↦ different run jp rot (eq.symm ▸ add)),
      a,add⟩
  rintro ⟨j,seen,rot,out,l,hl,lt,a,add⟩
  exact ⟨j,mem_earlier.mpr ⟨seen,rot,lt.le.trans
    (le_sup (f := id) (Scan.mem_added.mpr ⟨hl,a,add⟩))⟩,out⟩

theorem Missing.not_once (bad : Missing t b s v)
    (run : Replay.RealLog q hh k t) (pos : Positive t.dag s) : ¬ Timing.Once t.log b := by
  intro once
  obtain ⟨j,seen,rot,_,l,hl,lt,a,add⟩ := (missing_pair run pos).mp bad
  exact lt.asymm ((once.joined_first run.log).in_order pos.pos j seen rot l hl a add)

theorem Missing.exclusive (bad : Missing t b s v) (log : EntryLog t.dag t.log)
    (left : Positive t.dag s) (right : Positive t.dag v) : ¬ Missing t b v s := by
  have a := (missing_iff log left right).mp bad
  have c := Turns.restart_add t s b
  have d := Turns.restart_add t v b
  rw [missing_iff log right left]
  omega

end Renewal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

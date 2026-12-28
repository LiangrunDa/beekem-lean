module

public import Proofs.BeeKEM.Security.SelectLevelsClockMarkParallel

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Scan (later lastAdd issuedAfter)

variable {i j : Slot q} {hh : 0 < h} {k c r d : Nat} {t : Transcript (User m)}
    {x : User m} {s : View} {qs : List (Query (User m))}

open Timing (counter EntryLog)
open Turns (visible atSlot)
open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter (first first_steps first_value)
open Wide.Select.Meter.Log (Tables records Fits extract extract_value extract_steps extractBound
  extract_poly fits later_steps lastAdd_steps laterBound addBound later_poly)

variable {N : Nat} {R : Tables m}

inductive Reason (k : Nat) (i : Slot q) (t : Transcript (User m)) (x : User m)
    (s : View) : Fin 4 → Prop where
  | blind (none : ¬ visible t s) (zero : later t.log s x (i.val+1) = 0) :
      Reason k i t x s 0
  | behind (on : visible t s) (low : counter t.log s x < atSlot t i x)
      (zero : later t.log s x (i.val+1) = 0) : Reason k i t x s 1
  | concurrent (high : atSlot t i x + k ≤ counter t.log s x) (miss : i.val+1 ∉ s)
      (few : later t.log s x (i.val+1) < k)
      (many : surplus t k i x s < (parallel t i x s).card) : Reason k i t x s 2
  | reentry (enough : k ≤ later t.log s x (i.val+1))
      (join : ∃ a e, e ∈ s ∧ Query.add a x e ∈ t.log ∧ i.val+1 < e)
      (few : later t.log s x (lastAdd t.log s x) < k) : Reason k i t x s 3

variable (log : EntryLog t.dag t.log) (hit : Screen.Accept k i.val t)
    (leak : Query.compromise x s ∈ t.log)
include log hit leak

theorem seen_later (seen : i.val+1 ∈ s) : k ≤ later t.log s x (i.val+1) := by
  obtain ⟨a,ctr,asked⟩ := hit.2.1
  obtain ⟨o,ho,sub⟩ := ctou_covers (g := t.dag) seen hit.2.2
  have cases := hit.1.1.classify asked leak ho
  have before := (mem_insert.mp sub).resolve_left cases.2.2.2
  obtain ⟨pos,f,chain,first,last⟩ := cases.1.mp before
  rw [Scan.later_eq]
  exact chain.many_after (log.toActual.closed x s leak) (ctou_seen ho).1 pos last first

theorem reason (bad : later t.log s x (cut t i x s) < k) :
    Reason k i t x s (kind (records t.log) t.dag k i x s).value := by
  simp only [kind,Meter.Log.later_value]
  split
  · next lit =>
    have on := sees_iff.mp lit
    split
    · next active =>
      have le := (complete_iff log hit.2.2 leak).mp active
      have high := ((Turns.checkpoint hit).gap log hit.1.1 leak on).resolve_left le.not_gt
      split
      · next few =>
        apply Reason.concurrent high (fun seen ↦ few.not_ge (seen_later log hit leak seen)) few
        have eq := parallel_eq log hit.2.2 leak le
        change atSlot t i x + k ≤ counter t.log s x at high
        unfold surplus
        omega
      · next enough =>
        obtain ⟨join,low⟩ := joined_after (not_lt.mp enough) bad
        exact .reentry (not_lt.mp enough) join low
    · next missing =>
      have low := (complete_iff log hit.2.2 leak).not.mp missing
      exact .behind on (not_le.mp low) (behind_zero log hit.2.2 leak (not_le.mp low).le)
  · next dark =>
    have off := sees_iff.not.mp dark
    exact .blind off (behind_zero log hit.2.2 leak (by
      rw [Turns.zero_of_blind off]
      exact Nat.zero_le _))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock

module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsBound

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

def views (t : Transcript (User m)) (b : User m) : Finset View :=
  (((Scan.leaks t.log).filter fun p ↦ p.1 = b).map Prod.snd).toFinset

theorem mem_views : s ∈ views t b ↔ Query.compromise b s ∈ t.log := by
  simp [views,List.mem_map,Prod.exists]

def segment (k : Nat) (t : Transcript (User m)) (s : View) (b : User m) : Finset Nat :=
  let c := counter t.log s b
  let rows := Ioc (c - (tailRows k t s b).card) c
  if c < restart t s b + k then insert 0 rows else rows

theorem zero_segment : 0 ∈ segment k t s b ↔ counter t.log s b < restart t s b + k := by
  simp only [segment]
  split <;> rename_i test <;> simp [test]

theorem positive_segment (pos : 0 < r) :
    r ∈ segment k t s b ↔
      r ∈ Ioc (counter t.log s b - (tailRows k t s b).card) (counter t.log s b) := by
  simp only [segment]
  split <;> simp [pos.ne']

theorem at_segment (log : EntryLog t.dag t.log) (leak : Query.compromise b s ∈ t.log)
    (rot : Query.update b (j.val+1) ∈ t.log) :
    atSlot t j b ∈ segment k t s b ↔ j.val+1 ∈ s ∧ Scan.issuedAfter t.log s b (j.val+1) < k :=
  (positive_segment (pos_at rot)).trans (retained_rank log leak rot).symm

theorem card_segment (run : Replay.RealLog q hh k t) (leak : Query.compromise b s ∈ t.log) :
    (segment k t s b).card ≤ k := by
  have le := tail_le k t s b
  simp only [segment]
  split
  · rename_i ini
    have lt := tail_strict run leak ini
    rw [card_insert_of_notMem (by simp),Nat.card_Ioc]
    omega
  rw [Nat.card_Ioc]
  have hi := tail_bound k t s b
  omega

def bans (k : Nat) (t : Transcript (User m)) (b : User m) :=
  (views t b).biUnion fun s ↦ segment k t s b

theorem mem_bans :
    r ∈ bans k t b ↔ ∃ s, Query.compromise b s ∈ t.log ∧ r ∈ segment k t s b := by
  simp only [bans,mem_biUnion,mem_views]

theorem bans_bound (run : Replay.RealLog q hh k t) (b : User m) :
    (bans k t b).card ≤ (views t b).card * k := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s := views t b)
    (fun _ mem ↦ card_segment run (mem_views.mp mem))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns

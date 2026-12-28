module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsSplit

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

def tailRows (k : Nat) (t : Transcript (User m)) (s : View) (b : User m) : View :=
  s.filter fun e ↦ (b,e) ∈ Scan.updates t.log ∧ Scan.issuedAfter t.log s b e < k

theorem mem_tail {e : Nat} :
    e ∈ tailRows k t s b ↔ e ∈ s ∧ Query.update b e ∈ t.log ∧
      Scan.issuedAfter t.log s b e < k := by
  rw [tailRows,mem_filter,Scan.mem_updates]

theorem tail_le (k : Nat) (t : Transcript (User m)) (s : View) (b : User m) :
    (tailRows k t s b).card ≤ counter t.log s b := by
  rw [Timing.counter_eq]
  apply card_le_card
  intro e mem
  obtain ⟨seen,rot,_⟩ := mem_tail.mp mem
  exact mem_rotations.mpr ⟨seen,rot⟩

theorem retained {e : Nat} (seen : e ∈ s) (rot : Query.update b e ∈ t.log) :
    Scan.issuedAfter t.log s b e < k ↔ Scan.later t.log s b e < (tailRows k t s b).card := by
  rw [Scan.later_eq]
  constructor
  · intro lt
    apply card_lt_card
    constructor
    · intro l mem
      obtain ⟨inSet,after⟩ := mem_filter.mp mem
      obtain ⟨live,up⟩ := mem_rotations.mp inSet
      exact mem_tail.mpr ⟨live,up,(Scan.issuedAfter_antitone after.le).trans_lt lt⟩
    · intro sub
      exact (lt_irrefl e) (mem_filter.mp (sub (mem_tail.mpr ⟨seen,rot,lt⟩))).2
  intro lt
  by_contra full
  apply lt.not_ge
  apply card_le_card
  intro l mem
  obtain ⟨live,up,later⟩ := mem_tail.mp mem
  exact mem_filter.mpr ⟨mem_rotations.mpr ⟨live,up⟩,lt_of_not_ge fun le ↦
    full ((Scan.issuedAfter_antitone le).trans_lt later)⟩

theorem retained_rank (log : EntryLog t.dag t.log) (leak : Query.compromise b s ∈ t.log)
    (rot : Query.update b (j.val+1) ∈ t.log) :
    (j.val+1 ∈ s ∧ Scan.issuedAfter t.log s b (j.val+1) < k) ↔
      atSlot t j b ∈ Ioc (counter t.log s b - (tailRows k t s b).card) (counter t.log s b) := by
  rw [mem_Ioc,and_comm (a := _ < atSlot t j b),← seen_iff log leak rot]
  refine and_congr_right fun seen ↦ ?_
  rw [retained seen rot]
  have eq := split_at log leak rot seen
  have pos := pos_at rot
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns

module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsRanks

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

def extra (t : Transcript (User m)) (s : View) (b : User m) (o : Nat) :=
  ((Scan.added t.log s b \ s.filter (fun l ↦ (b,l) ∈ Scan.updates t.log)).filter
    (o < ·)).card

theorem extra_eq (o : Nat) : extra t s b o =
    ((Scan.added t.log s b \ Security.rotations t.log s b).filter (o < ·)).card := by
  have eq : s.filter (fun l ↦ (b,l) ∈ Scan.updates t.log) = Security.rotations t.log s b := by
    ext l
    rw [mem_filter,Scan.mem_updates,mem_rotations]
  rw [extra,eq]

theorem issued (t : Transcript (User m)) (s : View) (b : User m) (o : Nat) :
    Scan.issuedAfter t.log s b o = Scan.later t.log s b o + extra t s b o := by
  rw [Scan.issuedAfter,Scan.later_eq,extra_eq]
  let a := Security.rotations t.log s b
  let d := Scan.added t.log s b \ a
  have dis : Disjoint (a.filter (o < ·)) (d.filter (o < ·)) := by
    exact disjoint_left.mpr fun _ x y ↦
      (mem_sdiff.mp (mem_filter.mp y).1).2 (mem_filter.mp x).1
  rw [← card_union_of_disjoint dis]
  congr 1
  ext l
  simp only [a,d,mem_filter,mem_union,mem_sdiff,Scan.mem_personalEvents,
    Scan.mem_added,mem_rotations]
  tauto

theorem extra_zero (ord : InOrder t.log s b) (seen : j.val+1 ∈ s)
    (rot : Query.update b (j.val+1) ∈ t.log) : extra t s b (j.val+1) = 0 := by
  rw [extra_eq,card_eq_zero]
  refine eq_empty_of_forall_notMem fun o mem ↦ ?_
  obtain ⟨inDiff,lt⟩ := mem_filter.mp mem
  obtain ⟨inside,a,add⟩ := Scan.mem_added.mp (mem_sdiff.mp inDiff).1
  exact lt.asymm (ord _ seen rot _ inside a add)

theorem row_iff (log : EntryLog t.dag t.log) (leak : Query.compromise b s ∈ t.log)
    (rot : Query.update b (j.val+1) ∈ t.log) :
    (j.val+1 ∈ s ∧ Scan.issuedAfter t.log s b (j.val+1) < k) ↔
      atSlot t j b ≤ counter t.log s b ∧
        counter t.log s b + extra t s b (j.val+1) < atSlot t j b+k := by
  rw [issued,seen_iff log leak rot]
  refine and_congr_right fun le ↦ ?_
  have eq := split_at log leak rot ((seen_iff log leak rot).mpr le)
  omega

def restart (t : Transcript (User m)) (s : View) (b : User m) :=
  counter t.log s b - Scan.later t.log s b (Scan.lastAdd t.log s b)

theorem restart_add (t : Transcript (User m)) (s : View) (b : User m) :
    restart t s b + Scan.later t.log s b (Scan.lastAdd t.log s b) = counter t.log s b := by
  rw [restart,Nat.sub_add_cancel]
  rw [Scan.later_eq,Timing.counter_eq]
  exact card_filter_le _ _

theorem restart_zero (log : EntryLog t.dag t.log) (leak : Query.compromise b s ∈ t.log)
    (ord : InOrder t.log s b) : restart t s b = 0 := by
  rw [restart,Scan.later_eq,ord.filter_eq (log.toActual.snapshot leak),Timing.counter_eq,
    Nat.sub_self]

theorem initial_iff :
    Scan.later t.log s b (Scan.lastAdd t.log s b) < k ↔
    counter t.log s b < restart t s b + k := by
  have eq := restart_add t s b
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns

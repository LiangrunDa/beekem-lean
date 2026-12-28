module

public import Proofs.BeeKEM.Security.SelectLevelsFoldReceiptAfter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset
open Online
open Scan (lastAdd later personalEvents)
open LeafChoice (blocked exposed)
open RunBook.Restriction (retained latest)

variable {m q h k r l : Nat} {hh : 0 < h} {i j : Slot q}
    {t : Transcript (User m)} {s : View} {b a : User m}

def finish (q : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Ioc (i.val+1) (q - t.log.countP readOnly)

def used (i : Slot q) (t : Transcript (User m)) (b : User m) :=
  personalEvents t.log (finish q i t) b

theorem read_budget (hit : Screen.Accept k i.val t) :
    (exposed t).card + 1 ≤ t.log.countP readOnly := by
  classical
  let read := t.log.filter readOnly
  let who : Query (User m) → Option (User m)
    | .compromise b _ => some b
    | _ => none
  have sub : insert none ((exposed t).image some) ⊆ read.toFinset.image who := by
    intro x mem
    rcases mem_insert.mp mem with rfl|old
    · obtain ⟨a,c,ask⟩ := hit.2.1
      exact mem_image.mpr ⟨.challenge a c (i.val+1),List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨ask,rfl⟩),rfl⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp old
    obtain ⟨s,leak⟩ := LeafChoice.mem_exposed.mp hb
    exact mem_image.mpr ⟨.compromise b s,List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨leak,rfl⟩),rfl⟩
  have le := (card_le_card sub).trans (card_image_le.trans (List.toFinset_card_le read))
  rw [card_insert_of_notMem (by simp),card_image_of_injective _ (fun _ _ ↦ Option.some.inj)] at le
  rw [List.countP_eq_length_filter]
  exact le

variable (run : Replay.RealLog q hh k t)
include run

theorem end_time (leak : Query.compromise b s ∈ t.log) (mem : r ∈ s) :
    r + t.log.countP readOnly ≤ q := by
  cases run with
  | mk K e f x y w B limit _ _ =>
    have sub := (Lineage.views hh K e f k x y w B b s leak).1
    have hi := derived (generate m q h hh K e) k (x,y) w B f limit (sub mem)
    rw [Nat.add_right_comm r 1] at hi
    exact Nat.le_of_succ_le_succ hi

theorem used_bound (leak : Query.compromise b s ∈ t.log) :
    Scan.issuedAfter t.log s b (i.val+1) ≤ (used i t b).card := by
  apply card_le_card
  intro r mem
  obtain ⟨own,lt⟩ := mem_filter.mp mem
  obtain ⟨seen,what⟩ := Scan.mem_personalEvents.mp own
  exact Scan.mem_personalEvents.mpr ⟨mem_Ioc.mpr ⟨lt,Nat.le_sub_of_add_le
    (end_time run leak seen)⟩,what⟩

theorem total (A : Finset (User m)) :
    ∑ b ∈ A, (used i t b).card ≤ q - t.log.countP readOnly - (i.val+1) := by
  have apart : (A : Set (User m)).PairwiseDisjoint (used i t) := by
    intro x _ y _ ne
    refine disjoint_left.mpr fun e hx hy ↦ ne (RunBook.unique_personal run ?_ hx hy)
    exact Nat.zero_lt_of_lt (mem_Ioc.mp (Scan.mem_personalEvents.mp hx).1).1
  rw [← card_biUnion apart,← Nat.card_Ioc]
  apply card_le_card
  intro e he
  obtain ⟨_,_,own⟩ := mem_biUnion.mp he
  exact (Scan.mem_personalEvents.mp own).1

variable (hit : Screen.Accept k i.val t)
include hit

theorem budget (A D : Finset (User m)) (sub : D ⊆ A)
    (got : ∀ b ∈ A, ∃ s, Query.compromise b s ∈ t.log ∧ i.val+1 ∈ s)
    (again : ∀ b ∈ D, ∃ s, Query.compromise b s ∈ t.log ∧ i.val+1 ∈ s ∧ stale k t b s) :
    i.val+1 + A.card*k + D.card + t.log.countP readOnly ≤ q := by
  have low (b) (mem : b ∈ A) : k + (if b ∈ D then 1 else 0) ≤ (used i t b).card := by
    split
    · rename_i late
      obtain ⟨s,leak,yes,bad⟩ := again b late
      exact (extra run hit leak yes bad).trans (used_bound run leak)
    obtain ⟨s,leak,yes⟩ := got b mem
    exact (after run hit leak yes).trans (Scan.later_le.trans (used_bound run leak))
  have bound := (sum_le_sum low).trans (total (i := i) run A)
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_boole] at bound
  have eq : A.filter (· ∈ D) = D := by
    ext b
    exact mem_filter.trans (and_iff_right_of_imp (fun h ↦ sub h))
  rw [eq,Nat.cast_id] at bound
  have req := requests run hit
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting.Receipt

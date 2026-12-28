module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSplitBillResult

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

def delivered (i : Slot q) (t : Transcript (User m)) :=
  ∀ b s, Query.compromise b s ∈ t.log → i.val+1 ∈ s

def stale (k : Nat) (t : Transcript (User m)) (b : User m) (s : View) :=
  later t.log s b (lastAdd t.log s b) < k

theorem blocked_iff :
    b ∈ blocked k t ↔ ∃ s, Query.compromise b s ∈ t.log ∧ stale k t b s := by
  rw [LeafChoice.blocked,mem_filter,and_iff_right (mem_univ _),← Bool.not_eq_true,
    Common.Pack.Labeling.permitted_initial]
  simp [stale]

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem after (leak : Query.compromise b s ∈ t.log) (seen : i.val+1 ∈ s) :
    k ≤ later t.log s b (i.val+1) := by
  obtain ⟨_,_,asked⟩ := hit.2.1
  obtain ⟨o,ho,sub⟩ := ctou_covers (g := t.dag) seen hit.2.2
  have cases := hit.1.1.classify asked leak ho
  have early := (mem_insert.mp sub).resolve_left cases.2.2.2
  obtain ⟨pos,f,chain,first,last⟩ := cases.1.mp early
  rw [Scan.later_eq]
  exact chain.many_after (run.log.toActual.closed b s leak) (ctou_seen ho).1 pos last first

theorem add_ne_update (pos : 0 < l) (add : Query.add a b l ∈ t.log)
    (rot : Query.update b l ∈ t.log) : False := by
  obtain ⟨_,_,log,_,_⟩ := sample run hit.2.2
  have records := log.records l pos
  cases ((records _).mp (Roster.add_log.mpr add)).2.symm.trans
    ((records _).mp (Roster.update_log.mpr rot)).2

theorem returned (leak : Query.compromise b s ∈ t.log) (seen : i.val+1 ∈ s)
    (low : stale k t b s) :
    ∃ e ∈ s, i.val+1 < e ∧ Query.update b e ∈ t.log ∧
      ∃ l ∈ s, e < l ∧ ∃ a, Query.add a b l ∈ t.log := by
  have big := after run hit leak seen
  unfold stale at low
  rw [Scan.later_eq] at big low
  obtain ⟨e,he,out⟩ := exists_mem_notMem_of_card_lt_card (low.trans_le big)
  obtain ⟨rot,lt⟩ := mem_filter.mp he
  obtain ⟨mem,up⟩ := mem_rotations.mp rot
  refine ⟨e,mem,lt,up,?_⟩
  have pos := (Nat.zero_le _).trans_lt lt
  have no : ¬ lastAdd t.log s b < e := fun le ↦ out (mem_filter.mpr ⟨rot,le⟩)
  rw [Scan.lastAdd_lt pos] at no
  push Not at no
  obtain ⟨l,hl,a,add,le⟩ := no
  exact ⟨l,hl,lt_of_le_of_ne le (by rintro rfl; exact add_ne_update run hit pos add up),a,add⟩

theorem extra (leak : Query.compromise b s ∈ t.log) (seen : i.val+1 ∈ s)
    (low : stale k t b s) :
    k+1 ≤ Scan.issuedAfter t.log s b (i.val+1) := by
  obtain ⟨e,_,lt,_,l,hl,le,a,add⟩ := returned run hit leak seen low
  have big := after run hit leak seen
  rw [Scan.later_eq] at big
  let U := (Security.rotations t.log s b).filter (i.val+1 < ·)
  have new : l ∉ U := fun mem ↦ add_ne_update run hit (Nat.zero_lt_of_lt (lt.trans le)) add
    (mem_rotations.mp (mem_filter.mp mem).1).2
  rw [Scan.issuedAfter]
  have bound : k+1 ≤ (insert l U).card := by rw [card_insert_of_notMem new]; exact Nat.succ_le_succ big
  refine bound.trans (card_le_card (insert_subset (mem_filter.mpr
    ⟨Scan.mem_personalEvents.mpr ⟨hl,.inl ⟨a,add⟩⟩,lt.trans le⟩) ?_))
  intro r mem
  obtain ⟨rot,late⟩ := mem_filter.mp mem
  obtain ⟨mem,up⟩ := mem_rotations.mp rot
  exact mem_filter.mpr ⟨Scan.mem_personalEvents.mpr ⟨mem,.inr up⟩,late⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting.Receipt

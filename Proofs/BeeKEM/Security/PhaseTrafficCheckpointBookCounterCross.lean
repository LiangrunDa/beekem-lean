module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterAudit
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryRejoin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Counter

namespace Cross

open Recovery (AtCut)

def start : List (Request (User 1)) := [
  .create 0 [], .add 0 1, .deliver 0 2 1, .update 1, .deliver 1 1 0, .update 0, .deliver 0 3 1,
  .compromise 0, .remove 0 1, .update 0, .update 1, .reveal 1 2]

def extra : Bool → List (Request (User 1))
  | false => [.compromise 1, .update 0, .deliver 1 2 0]
  | true => [.update 1, .compromise 1, .deliver 1 2 0, .deliver 1 3 0]

def ctr (more : Bool) (x : User 1) : Nat :=
  if x = 0 then (if more then 7 else 8) else if more then 5 else 4

def finish (more : Bool) : List (Request (User 1)) :=
  let a := ctr more 0
  let b := ctr more 1
  extra more ++ [
    .add 0 1, .deliver 0 (a-1) 1, .update 1, .deliver 1 (b-1) 0,
    .update 0, .update 1, .challenge 0 a, .challenge 1 b, .deliver 0 a 1, .deliver 1 b 0,
    .update 0, .update 1, .compromise 0, .compromise 1]

def requests (more : Bool) := start ++ finish more

def sample (more : Bool) := Recovery.Quick.run (U := User 1) none (requests more)

def plan : Plan 1 29 := Vector.replicate 2 ⟨.compromise,1,0⟩

def answers (more : Bool) := Recovery.Quick.receipts (U := User 1) none ∅ 0 (requests more)

def second (more : Bool) : View :=
  if more then insert 7 (insert 6 (Finset.Icc 1 3)) else insert 6 (Finset.Icc 1 3)

def snapshots (more : Bool) : List (User 1 × View) :=
  [(0,Finset.Icc 1 3),(1,second more),(0,insert 12 (Finset.Icc 1 11)),(1,insert 13 (Finset.Icc 1 11))]

def offset (more : Bool) : Nat := if more then 22 else 21

set_option maxRecDepth 5500 in
set_option maxHeartbeats 2500000 in
private theorem measured (more : Bool) :
    let t := sample more
    let cs := answers more
    let j := offset more
    Scan.updates t.log = [(1,2),(0,3),(0,5),(1,6),(if more then 1 else 0,7),
      (1,9),(0,10),(1,11),(0,12),(1,13)] ∧
    Scan.leaks t.log = snapshots more ∧
    Scan.joins t.log = [(0,1,1),(0,1,8)] ∧ Scan.points t.log = {10,11} ∧
    t.dag.past 10 = Finset.Icc 1 9 ∧ t.dag.past 11 = Finset.Icc 1 9 ∧
    (Cost.check t.dag 1 t.log).value = true ∧
    cs[11]? = some (.reveal 1 6) ∧ cs[j]? = some (.challenge 0 10 0) ∧
    cs[j+1]? = some (.challenge 1 11 1) ∧
    Audit.test plan (fun _ ↦ true) t = true ∧
    Recovery.Fixed.test (10 : Wide.Slot 29) 24 t.log = true ∧
    label (field plan) t 4 = 1 ∧ label (field plan) t 5 = 0 ∧
    label (field plan) t 6 = (if more then 0 else 1) := by
  simp only [Recovery.Fixed.test,Cost.check,Cost.relevant,← Check.Eval.ids_eq]
  cases more <;> decide +kernel

theorem stages (more : Bool) : Stages plan (fun _ ↦ true) (sample more) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ok,_⟩ := measured more
  exact Audit.test_iff.mp ok

theorem pinned (more : Bool) : Pinned.End (11 : Fin (29+2)) (sample more).log := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ok,_⟩ := measured more
  exact .inr ⟨10,rfl,Recovery.Fixed.tested ok⟩

theorem selected (more : Bool) :
    label (field plan) (sample more) 4 = 1 ∧ label (field plan) (sample more) 5 = 0 ∧
    label (field plan) (sample more) 6 = (if more then 0 else 1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := measured more
  exact h

theorem score (more : Bool) : Game.Accept 1 true (sample more) := by
  obtain ⟨_,_,_,_,_,_,ok,_⟩ := measured more
  exact ⟨(Cost.check_iff _ _ _).mp ok,by rw [sample,Recovery.Quick.run_eq,Check.Eval.guess]⟩

theorem history (more : Bool) :
    let t := sample more
    Scan.leaks t.log = snapshots more ∧ Scan.joins t.log = [(0,1,1),(0,1,8)] ∧
    Scan.points t.log = {10,11} ∧
    t.dag.past 10 = Finset.Icc 1 9 ∧ t.dag.past 11 = Finset.Icc 1 9 := by
  obtain ⟨_,leaks,joins,pts,a,b,_⟩ := measured more
  exact ⟨leaks,joins,pts,a,b⟩

theorem replies (more : Bool) :
    let cs := Check.Receipt.list (U := User 1) none ∅ 0 (requests more)
    let j := offset more
    cs[11]? = some (.reveal 1 6) ∧ cs[j]? = some (.challenge 0 10 0) ∧
    cs[j+1]? = some (.challenge 1 11 1) := by
  obtain ⟨_,_,_,_,_,_,_,a,b,c,_⟩ := measured more
  rw [← Recovery.Quick.receipts_eq]
  exact ⟨a,b,c⟩

theorem not_one_cut (lo : Wide.Slot 29) (early : User 1 → Bool) :
    ¬AtCut lo early (sample true) := by
  intro yes
  obtain ⟨rows,leaks,_,pts,_,_⟩ := measured true
  let t := sample true
  have hit : Targets (Common.all 1) t.log (9 : Wide.Slot 29) := by
    have seen : 10 ∈ Scan.points t.log := by rw [pts]; exact Finset.mem_insert_self ..
    obtain ⟨⟨u,c,asked⟩,_,up⟩ := Scan.mem_points.mp seen
    exact ⟨⟨u,c,rfl,asked⟩,up⟩
  have leak : Query.compromise 1 (second true) ∈ t.log := by
    rw [← Scan.mem_leaks,leaks]
    decide
  have six : Query.update 1 6 ∈ t.log := by rw [← Scan.mem_updates,rows]; decide
  have lim := yes.2 9 hit 1 _ leak
  have low : 6 ≤ lo.val := by
    rcases lim with ⟨_,small⟩ | ⟨mem,_⟩
    · exact (small 6 (by decide) six).resolve_right (by decide)
    exact ((by decide : 10 ∉ second true) mem).elim
  have old : Recovery.Quick.root t.dag t.log 11 0 = some (some 5) := by decide +kernel
  rw [Recovery.Quick.root_eq,Check.Eval.root_eq] at old
  have other : Targets (Common.all 1) t.log (10 : Wide.Slot 29) := by
    have seen : 11 ∈ Scan.points t.log := by rw [pts]; decide
    obtain ⟨⟨u,c,asked⟩,_,up⟩ := Scan.mem_points.mp seen
    exact ⟨⟨u,c,rfl,asked⟩,up⟩
  have eleven : Query.update 1 11 ∈ t.log := by rw [← Scan.mem_updates,rows]; decide
  obtain ⟨bound,ok⟩ := yes.1 10 other
  have le : lo.val+1 ≤ 11 := Nat.succ_le_succ bound
  have node : 11 ∈ t.dag.atEvent ((10 : Wide.Slot 29).val+1) := Finset.mem_insert_self ..
  rcases ok 11 node le 1 eleven 0 (by decide) (active_of_source old) with
    ⟨_,first⟩ | ⟨e,mem,hi,up,_⟩
  · cases old.symm.trans first
  have h := t.dag.ranked mem
  have no10 : 10 ∉ t.dag.past 11 := by rw [(history true).2.2.2.2]; decide
  have ne : e ≠ 10 := fun eq ↦ no10 (eq ▸ mem)
  rw [← Scan.mem_updates,rows] at up
  simp +decide at up
  omega

end Cross

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

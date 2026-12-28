module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryRejoin
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryProgram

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

namespace Recovery

namespace Choice

open Check.Receipt (Walk)
open Live.Wave

def start : List (Request (User 2)) := Rejoin.requests.take 17 ++ [.reveal 0 4]

def finish : Bool → List (Request (User 2))
  | true => Rejoin.requests.drop 17
  | false => [
    .update 0, .update 1, .update 2,
    .challenge 0 5, .challenge 1 3, .challenge 2 2,
    .deliver 0 5 1, .deliver 0 5 2, .deliver 1 3 0,
    .deliver 1 3 2, .deliver 2 2 0, .deliver 2 2 1,
    .update 0, .update 1, .update 2, .compromise 0, .compromise 1, .compromise 2]

def requests (again : Bool) := start ++ finish again
def sample (again : Bool) := Quick.run (U := User 2) none (requests again)
def answers (again : Bool) := Quick.receipts (U := User 2) none ∅ 0 (requests again)

def first (again : Bool) : Nat := if again then 14 else 7
def offset (again : Bool) : Nat := if again then 38 else 21
def cut (again : Bool) : Wide.Slot 52 := if again then 8 else 0
def later := Finset.Icc 1 9
def snapshots : Bool → List (User 2 × View)
  | true => Rejoin.snapshots
  | false => [(0,insert 10 later),(1,insert 11 later),(2,insert 12 later)]

def samePast (again : Bool) (t : Trace 2) : Prop :=
  let d := first again
  let v := Finset.Icc 1 (d-1)
  t.dag.past d = v ∧ t.dag.past (d+1) = v ∧ t.dag.past (d+2) = v

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private theorem measured (again : Bool) :
    let t := sample again
    let cs := answers again
    let d := first again
    let j := offset again
    Scan.leaks t.log = snapshots again ∧
    Scan.points t.log = {d,d+1,d+2} ∧
    (t.dag.past d = Finset.Icc 1 (d-1) ∧ t.dag.past (d+1) = Finset.Icc 1 (d-1) ∧
      t.dag.past (d+2) = Finset.Icc 1 (d-1)) ∧
    (Cost.check t.dag 1 t.log).value = true ∧
    challengeCount t.log = 3 ∧
    cs[17]? = some (.reveal 0 6) ∧ cs[j]? = some (.challenge 0 d 0) ∧
    cs[j+1]? = some (.challenge 1 (d+1) 1) ∧ cs[j+2]? = some (.challenge 2 (d+2) 2) ∧
    Quick.test Quick.root (cut again) (fun _ ↦ again) t = true := by
  simp only [Cost.check,Cost.relevant,← Check.Eval.ids_eq]
  cases again <;> decide +kernel

set_option maxRecDepth 7000 in
private theorem old :
    let t := sample false
    Scan.updates t.log = [(1,2),(2,4),(1,5),(0,6),(0,7),(1,8),(2,9),(0,10),(1,11),(2,12)] ∧
    Quick.root t.dag t.log 7 2 = some (some 4) ∧ Quick.root t.dag t.log 4 0 = some none := by
  decide +kernel

theorem passed (again : Bool) : AtCut (cut again) (fun _ ↦ again) (sample again) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ok⟩ := measured again
  rw [Quick.test_eq] at ok
  exact Audit.test_iff.mp ok

theorem target (again : Bool) {i : Wide.Slot 52} (eq : i.val+1 = first again) :
    Targets (Common.all 2) (sample again).log i := by
  have hit : i.val+1 ∈ Scan.points (sample again).log := by
    rw [(measured again).2.1,eq]
    exact Finset.mem_insert_self _ _
  obtain ⟨⟨u,c,asked⟩,_,up⟩ := Scan.mem_points.mp hit
  exact ⟨⟨u,c,rfl,asked⟩,up⟩

theorem accepted (again : Bool) : Game.Accept 1 true (sample again) := by
  obtain ⟨_,_,_,safe,_⟩ := measured again
  exact ⟨(Cost.check_iff _ _ _).mp safe,by rw [sample,Quick.run_eq,Check.Eval.guess]⟩

theorem shared (again : Bool) : samePast again (sample again) := (measured again).2.2.1

theorem replies (again : Bool) :
    let cs := Check.Receipt.list (U := User 2) none ∅ 0 (requests again)
    let d := first again
    let j := offset again
    cs[17]? = some (.reveal 0 6) ∧ cs[j]? = some (.challenge 0 d 0) ∧
    cs[j+1]? = some (.challenge 1 (d+1) 1) ∧ cs[j+2]? = some (.challenge 2 (d+2) 2) := by
  obtain ⟨_,_,_,_,_,a,b,c,d,_⟩ := measured again
  rw [← Quick.receipts_eq]
  exact ⟨a,b,c,d⟩

variable {lo : Wide.Slot 52} {early : User 2 → Bool}

theorem accesses (yes : AtCut lo early (sample true)) : early 0 = true := by
  have leak : Query.compromise 0 Rejoin.before ∈ (sample true).log := by
    rw [← Scan.mem_leaks,(measured true).1]
    exact List.mem_cons_self
  have pair := yes.2 13 (target true rfl) 0 _ leak
  exact (pair.resolve_right (fun h ↦ (by decide : 13+1 ∉ Rejoin.before) h.1)).1

theorem needs_initial (yes : AtCut lo early (sample false)) : early 0 ≠ true := by
  let t := sample false
  obtain ⟨rows,last,initial⟩ := old
  rw [Quick.root_eq,Check.Eval.root_eq] at last initial
  have hi : (6 : Wide.Slot 52).val + 1 = 7 := rfl
  obtain ⟨_,fresh⟩ := yes.1 6 (target false rfl)
  rw [hi] at fresh
  have up7 : Query.update 0 7 ∈ t.log := by
    rw [← Scan.mem_updates,rows]
    decide
  have up4 : Query.update 2 4 ∈ t.log := by
    rw [← Scan.mem_updates,rows]
    decide
  have lo4 : lo.val + 1 ≤ 4 := by
    have lo7 := Nat.succ_le_succ (yes.1 6 (target false rfl)).1
    rcases fresh 7 (Finset.mem_insert_self _ _) lo7 0 up7 2 (by decide)
        (active_of_source last) with ⟨_,h⟩ | ⟨e,mem,le,up,_⟩
    · cases last.symm.trans h
    have lower := t.dag.ranked mem
    rw [← Scan.mem_updates,rows] at up
    simp +decide at up
    omega
  have mem : 4 ∈ t.dag.atEvent 7 := by
    have v := (shared false).1
    change t.dag.past 7 = Finset.Icc 1 6 at v
    rw [DAG.atEvent,v]
    decide
  rcases fresh 4 mem lo4 2 up4 0 (by decide) (active_of_source initial) with
    ⟨h,_⟩ | ⟨e,he,_,up,_⟩
  · exact h
  have lower := t.dag.ranked he
  rw [← Scan.mem_updates,rows] at up
  simp +decide at up
  omega

theorem different {a b : Wide.Slot 52} {e f : User 2 → Bool}
    (short : AtCut a e (sample false)) (long : AtCut b f (sample true)) :
    e ≠ f := by
  rintro rfl
  exact needs_initial short (accesses long)

end Choice

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

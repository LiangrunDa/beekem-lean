module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryQuick
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckReceiptList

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

namespace Quick
open Check.Receipt

variable {U : Type} [DecidableEq U]

def receipts (st : Pack.Syntax.State U) (used : Taken U) (j : Nat) :
    List (Request U) → List (Kind U)
  | [] => []
  | r :: rs =>
    let a := read st used j r
    a.1 :: receipts (step st r).state a.2 (j + r.cost) rs

theorem receipts_eq (st : Pack.Syntax.State U) (used : Taken U) (j : Nat)
    (rs : List (Request U)) : receipts st used j rs = Check.Receipt.list st used j rs := by
  induction rs generalizing st used j with
  | nil => rfl
  | cons r rs ih =>
    simp only [receipts,Check.Receipt.list,ih,step_eq,Check.Eval.step_eq]

end Quick

namespace Rejoin

open Quick (run)
open Check.Receipt (Walk)
open Pack.Syntax Live.Wave

def requests : List (Request (User 2)) := [
  .create 0 [], .add 0 1, .deliver 0 2 1, .update 1, .deliver 1 1 0,
  .add 0 2, .deliver 0 3 1, .deliver 0 3 2,
  .update 2, .deliver 2 1 0, .deliver 2 1 1,
  .update 1, .deliver 1 2 0, .deliver 1 2 2,
  .update 0, .deliver 0 4 1, .deliver 0 4 2,
  .compromise 0, .compromise 1, .compromise 2,
  .remove 0 2, .deliver 0 5 1, .remove 0 1, .update 0,
  .add 0 1, .deliver 0 8 1, .update 1, .deliver 1 3 0,
  .add 0 2, .deliver 0 9 1, .deliver 0 9 2,
  .update 2, .deliver 2 2 0, .deliver 2 2 1,
  .update 0, .update 1, .update 2,
  .challenge 0 10, .challenge 1 4, .challenge 2 3,
  .deliver 0 10 1, .deliver 0 10 2, .deliver 1 4 0,
  .deliver 1 4 2, .deliver 2 3 0, .deliver 2 3 1,
  .update 0, .update 1, .update 2, .compromise 0, .compromise 1, .compromise 2]

def sample := run (U := User 2) none requests

def lo : Wide.Slot 51 := 8

def before := Finset.Icc 1 6
def after := Finset.Icc 1 16

def snapshots : List (User 2 × View) :=
  [(0,before),(1,before),(2,before),(0,insert 17 after),(1,insert 18 after),(2,insert 19 after)]

def erased (x : User 2) (d : Nat) : Query (User 2) → Bool
  | .remove a y e => decide (a = 0 ∧ y = x ∧ e = d)
  | _ => false

theorem removed {x : User 2} {d : Nat} (h : sample.log.any (erased x d) = true) :
    Query.remove 0 x d ∈ sample.log := by
  obtain ⟨r,mem,hit⟩ := List.any_eq_true.mp h
  cases r <;> try contradiction
  simp only [erased,decide_eq_true_eq] at hit
  obtain ⟨rfl,rfl,rfl⟩ := hit
  exact mem

def returns := Quick.receipts (U := User 2) none ∅ 0 requests

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private theorem measured :
    Scan.updates sample.log = [(1,2),(2,4),(1,5),(0,6),(0,9),(1,11),(2,13),
      (0,14),(1,15),(2,16),(0,17),(1,18),(2,19)] ∧
    Scan.leaks sample.log = snapshots ∧
    Scan.joins sample.log = [(0,1,1),(0,2,3),(0,1,10),(0,2,12)] ∧
    Scan.points sample.log = {14,15,16} ∧
    sample.dag.past 14 = Finset.Icc 1 13 ∧
    sample.dag.past 15 = Finset.Icc 1 13 ∧
    sample.dag.past 16 = Finset.Icc 1 13 ∧
    (Cost.check sample.dag 1 sample.log).value = true ∧
    sample.log.any (erased 2 7) = true ∧ sample.log.any (erased 1 8) = true ∧
    challengeCount sample.log = 3 ∧
    returns[37]? = some (.challenge 0 14 0) ∧
    returns[38]? = some (.challenge 1 15 1) ∧
    returns[39]? = some (.challenge 2 16 2) ∧
    Audit.test lo (fun _ ↦ true) sample = true := by
  rw [← Quick.test_eq]
  simp only [Cost.check,Cost.relevant,← Check.Eval.ids_eq]
  decide +kernel

theorem cut : AtCut lo (fun _ ↦ true) sample := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ok⟩ := measured
  exact Audit.test_iff.mp ok

theorem good : BeePred sample.dag 1 sample.log := by
  obtain ⟨_,_,_,_,_,_,_,safe,_⟩ := measured
  exact (Cost.check_iff _ _ _).mp safe

theorem accepted : Game.Accept 1 true sample :=
  ⟨good,by rw [sample,Quick.run_eq,Check.Eval.guess]⟩

structure Evidence (t : Trace 2) : Prop where
  first : Screen.Accept 1 13 t
  second : Screen.Accept 1 14 t
  third : Screen.Accept 1 15 t
  leaves : Query.remove 0 2 7 ∈ t.log ∧ Query.remove 0 1 8 ∈ t.log
  comes : Scan.joins t.log = [(0,1,1),(0,2,3),(0,1,10),(0,2,12)]
  updates : Scan.updates t.log = [(1,2),(2,4),(1,5),(0,6),(0,9),(1,11),(2,13),
    (0,14),(1,15),(2,16),(0,17),(1,18),(2,19)]
  exposed : Scan.leaks t.log = snapshots
  view : t.dag.past 14 = Finset.Icc 1 13 ∧ t.dag.past 15 = Finset.Icc 1 13 ∧
    t.dag.past 16 = Finset.Icc 1 13
  independent : Concurrent t.dag 14 15 ∧ Concurrent t.dag 14 16 ∧ Concurrent t.dag 15 16
  count : challengeCount t.log = 3
  covered : AtCut lo (fun _ ↦ true) t

theorem proof_of_run : Evidence sample := by
  obtain ⟨up,leaks,adds,pts,a,b,c,_,d,e,len,_⟩ := measured
  have mark (i : Nat) (mem : i+1 ∈ ({14,15,16} : View)) : Screen.Accept 1 i sample := by
    have h := Scan.mem_points.mp (pts.symm ▸ mem : i+1 ∈ Scan.points sample.log)
    exact ⟨accepted,h.1,h.2.2⟩
  refine ⟨mark 13 (by decide),mark 14 (by decide),mark 15 (by decide),
    ⟨removed d,removed e⟩,adds,up,leaks,⟨a,b,c⟩,?_,len,cut⟩
  simp only [Concurrent,a,b,c]
  decide

theorem responses :
    let cs := Check.Receipt.list (U := User 2) none ∅ 0 requests
    cs[37]? = some (.challenge 0 14 0) ∧ cs[38]? = some (.challenge 1 15 1) ∧
    cs[39]? = some (.challenge 2 16 2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,c,d,e,_⟩ := measured
  rw [← Quick.receipts_eq]
  exact ⟨c,d,e⟩

variable {P : Suite} {Ω : Type} {n : Nat}
    (D : Data (User 2) Ω P n) (f : Transform Ω n) (x : Ω) (y : Nat → Bits n)
    (w : Nat → Bool) (judge : Round.Judge (User 2) P n)

theorem counted : Game.QueryBound (Growing.play requests judge) 52 := Growing.budget _ _

theorem reached :
    Evidence (Public.visible ((D.derived f).game.run
      (Growing.play requests (fun _ ↦ true)) 1 w (x,y))) := by
  rw [Check.Eval.reachable,← Quick.run_eq]
  exact proof_of_run

theorem actual (k : Nat) :
    let t := Public.visible ((D.derived f).game.run (Growing.play requests judge) k w (x,y))
    let out := fun p : Public.Root (User 2) P ↦ f x p.op (D.rootOutput x p)
    let policy := Controller.schedule w y
    ∃ ys : List (Live.Wave.Response (User 2) P n),
      ys.length = 52 ∧ t = {sample with guess := judge (.inl (.ready (D.initial x)) :: ys)} ∧
      (∃ p : Public.Root (User 2) P, p.author = 0 ∧ p.op = 14 ∧ ys[37]? = some (.inr (some (policy 13 0 (out p))))) ∧
      (∃ p : Public.Root (User 2) P, p.author = 1 ∧ p.op = 15 ∧ ys[38]? = some (.inr (some (policy 14 1 (out p))))) ∧
      (∃ p : Public.Root (User 2) P, p.author = 2 ∧ p.op = 16 ∧ ys[39]? = some (.inr (some (policy 15 2 (out p))))) := by
  obtain ⟨rs,ys,b,path,reply,eq⟩ := Check.Receipt.run D f k x y w (Growing.play requests judge)
  obtain ⟨rfl,len,rfl⟩ := Check.Receipt.Walk.last (judge := judge) (front := requests)
    (hist := [.inl (.ready (D.initial x))]) path
  obtain ⟨a,c,d⟩ := responses
  refine ⟨ys,len,?_,Check.Receipt.challenged reply a,Check.Receipt.challenged reply c,
    Check.Receipt.challenged reply d⟩
  rw [sample,Quick.run_eq]
  exact eq

end Rejoin

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

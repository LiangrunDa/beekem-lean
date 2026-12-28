module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckEvalRun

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

namespace Check

namespace Trials

open Pack.Syntax Live.Wave

def requests : List (Request (User 2)) := [
  .create 0 [], .add 0 1, .deliver 0 2 1, .compromise 1,
  .update 1, .deliver 1 1 0, .add 0 2, .deliver 0 3 2, .compromise 2,
  .update 2, .deliver 0 3 1, .deliver 2 1 0, .deliver 2 1 1,
  .remove 0 2, .deliver 0 4 1, .add 0 2, .deliver 0 5 1,
  .deliver 0 5 2, .update 2, .deliver 2 2 0, .deliver 2 2 1,
  .update 0, .update 1, .challenge 0 6, .challenge 1 2,
  .deliver 0 6 1, .deliver 1 2 0,
  .update 0, .compromise 0, .update 1, .compromise 1]

def early (a : User 2) := decide (a ≠ 0)
def script : Form (User 2) := lines (B := 1) (fun _ ↦ requests)

def sample := Eval.run (U := User 2) none requests

def snapshots : List (User 2 × View) :=
  [(1,{1}), (2,{1,2,3}), (0,Finset.Icc 1 10), (1,insert 11 (Finset.Icc 1 9))]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    Eval.form (every 2 30) early script = true ∧
    (Cost.check sample.dag 1 sample.log).value = true ∧
    Scan.updates sample.log = [(1,2),(2,4),(2,7),(0,8),(1,9),(0,10),(1,11)] ∧
    Scan.leaks sample.log = snapshots ∧
    (0,2,6) ∈ Scan.joins sample.log ∧
    (sample.log.any (Screen.challengeAt 8) && sample.log.any (Screen.updateAt 8)) = true ∧
    (sample.log.any (Screen.challengeAt 9) && sample.log.any (Screen.updateAt 9)) = true ∧
    Concurrent sample.dag 8 9 ∧
    (sample.dag.past 8 = Finset.Icc 1 7 ∧ sample.dag.past 9 = Finset.Icc 1 7) ∧
    challengeCount sample.log = 2 := by
  simp only [Cost.check,Cost.relevant,← Eval.ids_eq,Concurrent]
  decide +kernel

theorem passed : verify (every 2 30) early script = true := by
  rw [← Eval.form_eq]
  exact checked.1

theorem scored : Game.Accept 1 true sample :=
  ⟨(Cost.check_iff _ _ _).mp checked.2.1,Eval.guess _ _⟩

theorem removed : Query.remove 0 2 5 ∈ sample.log :=
  List.mem_of_getElem? (show sample.log[13]? = some (.remove 0 2 5) from rfl)

theorem bounds : script.limit ≤ 31 := lines_limit fun _ ↦ le_rfl

variable {P : Suite} {Ω : Type} {n : Nat}

theorem permitted (judge : Round.Judge (User 2) P n) : script.Allows (Growing.play requests judge) :=
  lines_allows (rs := fun _ : Fin 1 ↦ requests) (fun _ ↦ List.cons_ne_nil _ _) (fun _ ↦ 0)
    (fun _ ↦ judge)

theorem allowed (judge : Round.Judge (User 2) P n) :
    Allowed (every 2 30) early (Growing.play requests judge) :=
  allowed_of_verify passed (permitted judge)

private theorem length_bound {A : Wide.Player P n 2} (ok : script.Allows A) :
    Game.QueryBound A 31 := fun z ↦ (ok.bound z).mono bounds

theorem counted (judge : Round.Judge (User 2) P n) :
    Game.QueryBound (Growing.play requests judge) 31 :=
  length_bound (permitted judge)

structure Evidence (t : Transcript (User 2)) : Prop where
  first : Screen.Accept 1 7 t
  second : Screen.Accept 1 8 t
  erase : Query.remove 0 2 5 ∈ t.log
  joined : Query.add 0 2 6 ∈ t.log
  updates : Scan.updates t.log = [(1,2),(2,4),(2,7),(0,8),(1,9),(0,10),(1,11)]
  leaks : Scan.leaks t.log = snapshots
  together : Concurrent t.dag 8 9
  firstView : t.dag.past 8 = Finset.Icc 1 7
  secondView : t.dag.past 9 = Finset.Icc 1 7
  count : challengeCount t.log = 2

theorem facts : Evidence sample := by
  obtain ⟨_,_,rows,leaks,added,fst,snd,both,past,count⟩ := checked
  exact ⟨⟨scored,(Screen.marked_iff _ _).mp fst⟩,⟨scored,(Screen.marked_iff _ _).mp snd⟩,
    removed,Scan.mem_joins.mp added,rows,leaks,both,past.1,past.2,count⟩

theorem reached (D : Data (User 2) Ω P n) (f : Transform Ω n)
    (x : Ω) (y : Nat → Bits n) (w : Nat → Bool) :
    let t := Public.visible ((D.derived f).game.run (Growing.play requests (fun _ ↦ true)) 1 w (x,y))
    Evidence t ∧ Common.clear 30 (Common.all 2) 1 t = true := by
  intro t
  have eq : t = sample := Eval.reachable D f 1 x y w requests
  have h : Evidence t := eq.symm ▸ facts
  exact ⟨h,(allowed (P := P) (n := n) (fun _ ↦ true)).cover D f 1 w (x,y) h.first.1.1⟩

end Trials

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

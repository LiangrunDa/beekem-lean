module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckTrials
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckPaths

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

namespace Switch

open Live.Wave
open Paths (Path verifyList)

variable {P : Suite} {Ω : Type} {n : Nat}

def start (spill : Bool) : List (Request (User 2)) := [
  .create 0 [], .add 0 1, .deliver 0 2 1, .compromise 1,
  .update 1, .deliver 1 1 0, .add 0 2, .deliver 0 3 2,
  if spill then .compromise 2 else .reveal 1 1,
  .update 2, .deliver 0 3 1, .deliver 2 1 0, .deliver 2 1 1]

def restore : List (Request (User 2)) := [
  .remove 0 2, .deliver 0 4 1, .add 0 2, .deliver 0 5 1,
  .deliver 0 5 2, .update 2, .deliver 2 2 0, .deliver 2 2 1]

def target (reset : Bool) : Nat := if reset then 8 else 5

def finish (reset : Bool) : List (Request (User 2)) :=
  let c := if reset then 6 else 4
  (if reset then restore else []) ++ [
    .update 0, .update 1, .challenge 0 c, .challenge 1 2, .deliver 0 c 1, .deliver 1 2 0,
    .update 0, .compromise 0, .update 1, .compromise 1]

def steps (spill reset : Bool) := start spill ++ finish reset

def early (spill : Bool) (x : User 2) : Bool :=
  if spill then Trials.early x else decide (x = 1)

def sample (spill reset : Bool) := Eval.run none (steps spill reset)

def Recorded (t : Trace 2) (j : Nat) : Prop :=
  (Cost.check t.dag 1 t.log).value = true ∧
  (t.log.any (Screen.challengeAt j) && t.log.any (Screen.updateAt j)) = true ∧
  (t.log.any (Screen.challengeAt (j+1)) && t.log.any (Screen.updateAt (j+1))) = true ∧
  Concurrent t.dag j (j+1) ∧ challengeCount t.log = 2

def Seen (spill reset : Bool) : Prop :=
  verifyList (every 2 30) (early spill) (steps spill reset) = true ∧
    Recorded (sample spill reset) (target reset)

theorem Recorded.facts {t v : Trace 2} {j : Nat} {b : Bool} (ok : Recorded t j)
    (pos : 0 < j) (eq : v = {t with guess := b}) :
    BeePred v.dag 1 v.log ∧ challengeCount v.log = 2 ∧
    v.log = t.log ∧ Concurrent v.dag j (j+1) ∧ Screen.Marked (j-1) v ∧ Screen.Marked j v := by
  subst v
  obtain ⟨safe,one,two,both,num⟩ := ok
  refine ⟨(Cost.check_iff _ _ _).mp safe,num,rfl,both,
    (Screen.marked_iff _ _).mp ?_,(Screen.marked_iff _ _).mp two⟩
  rw [Nat.sub_add_cancel pos]
  exact one

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem checked (spill reset : Bool) : Seen spill reset := by
  cases spill <;> cases reset <;>
    simp only [Seen,Recorded,Cost.check,Cost.relevant,← Eval.ids_eq,Concurrent] <;> decide +kernel

theorem trial : steps true true = Trials.requests := rfl

theorem short (spill reset : Bool) : (steps spill reset).length ≤ 31 := by
  cases reset <;> exact Nat.le_of_ble_eq_true rfl

def Chooses (spill : Bool) (A : Wide.Player P n 2) : Prop :=
  ∀ initial rs b, Path (A (.inl (.ready initial))) rs b → ∃ reset, rs = steps spill reset

theorem Chooses.allowed {spill : Bool} {A : Wide.Player P n 2} (ok : Chooses spill A) :
    Allowed (every 2 30) (early spill) A := by
  apply Paths.allowed.mpr
  intro initial rs b path
  obtain ⟨reset,rfl⟩ := ok _ _ _ path
  exact (checked spill reset).1

theorem Chooses.run {spill : Bool} {A : Wide.Player P n 2} (ok : Chooses spill A)
    (D : Data (User 2) Ω P n) (f : Transform Ω n) (x : Ω) (y : Nat → Bits n) (w : Nat → Bool) :
    let t := Public.visible ((D.derived f).game.run A 1 w (x,y))
    BeePred t.dag 1 t.log ∧ challengeCount t.log = 2 ∧
    Common.clear 30 (Common.all 2) 1 t = true ∧
    ∃ reset,
      let j := target reset
      t.log = (sample spill reset).log ∧ Concurrent t.dag j (j+1) ∧
      Screen.Marked (j-1) t ∧ Screen.Marked j t := by
  intro t
  obtain ⟨rs,b,path,eq⟩ := Paths.run D f 1 x y w A
  obtain ⟨reset,rfl⟩ := ok _ _ _ path
  have h : t = {sample spill reset with guess := b} := eq
  have pos : 0 < target reset := by cases reset <;> decide
  obtain ⟨yes,count,rest⟩ := (checked spill reset).2.facts pos h
  exact ⟨yes,count,ok.allowed.cover D f 1 w (x,y) yes,reset,rest⟩

end Switch

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

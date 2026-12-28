module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEvents

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

theorem Same.inputs (x : Same t r) (q h : Nat) :
    (Evidence.byLog q h 0 t).inputs = (Evidence.byLog q h 0 r).inputs := by
  funext j
  have msg := x.replay (HeaderLog.label (Evidence.separate m q h)) (q+1)
  simp only [Evidence.byLog,Evidence.observe,Evidence.view,x.issued,HeaderLog.peerRows,msg]

theorem open_leaf (q h : Nat) (t : Transcript (User m)) :
    (∀ x, (Evidence.byLog q h 0 t).initial x = true) ∧
      (∀ j, (Evidence.byLog q h 0 t).row j = true) := by
  let M : Profile m q := ⟨fun _ ↦ true,fun _ ↦ 1⟩
  obtain ⟨ini,rows⟩ := (Evidence.wallet (z := HeaderLog.label (Evidence.separate m q h))).mp
    (Profile.outside_zero M t)
  exact ⟨fun x ↦ ini x rfl,fun j ↦ rows j Nat.zero_lt_one⟩

theorem Same.byLog (x : Same t r) (q h : Nat) :
    Evidence.byLog q h 0 t = Evidence.byLog q h 0 r := by
  have ini : (Evidence.byLog q h 0 t).initial = (Evidence.byLog q h 0 r).initial :=
    funext fun b ↦ ((open_leaf q h t).1 b).trans ((open_leaf q h r).1 b).symm
  have rows : (Evidence.byLog q h 0 t).row = (Evidence.byLog q h 0 r).row :=
    funext fun j ↦ ((open_leaf q h t).2 j).trans ((open_leaf q h r).2 j).symm
  have eq := x.inputs q h
  exact congrArg₂ (fun a b ↦ Evidence.mk a b (Evidence.byLog q h 0 t).inputs) ini rows |>.trans
    (congrArg (Evidence.mk _ _) eq)

theorem Same.required (x : Same t r) (hh : 0 < h) (i : Slot q) :
    TracePlan.required hh i t = TracePlan.required hh i r := by
  rw [TracePlan.required,TracePlan.required,x.byLog]

theorem Same.feasible (x : Same t r) (h : Nat) (i : Slot q) :
    TracePlan.Feasible h i t ↔ TracePlan.Feasible h i r := by
  rw [TracePlan.Feasible,TracePlan.Feasible,x.byLog]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

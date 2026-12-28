module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
open Target (Choice ViewState Required advance)

variable {P : Suite} {n m q : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {i : Choice m q} {w : ViewState (User m)}
    {a b : Strategy (User m) R} {r s : Request (User m)}

variable (k : Nat) (C : Actor (User m) R σ)

theorem step (d j : Nat) (s : σ) :
    (machine k C).compile (d+1) (j,s) =
      match (C.move s).value with
      | .inl b => .stop b
      | .inr r =>
        if r.cost = 1 ∧ j ≠ 0 then
          .ask (skip m) (fun _ ↦ (machine k C).compile d (j-1,s))
        else .ask r (fun y ↦ (machine k C).compile d (j-1,(C.resume s y).value)) := by
  rw [Actor.compile]
  cases eq : (C.move s).value with
  | inl => simp [machine,eq,waiting]
  | inr r =>
    by_cases h : r.cost = 1 ∧ j ≠ 0 <;> simp [machine,eq,waiting,h]

theorem at_zero (d : Nat) (s : σ) :
    (machine k C).compile d (0,s) = C.compile d s := by
  induction d generalizing s with
  | zero =>
    simp only [Actor.compile,machine]
    cases (C.move s).value <;> simp [waiting]
  | succ d ih =>
    rw [step,Actor.compile]
    cases (C.move s).value <;> simp [ih]

theorem compile [Nonempty R] (d j : Nat) (s : σ)
    (budget : (pad j (C.compile d s)).Within d) :
    (machine k C).compile d (j,s) = pad j (C.compile d s) := by
  induction d generalizing j s with
  | zero =>
    simp only [Actor.compile,machine,pad]
    cases (C.move s).value with
    | inl => rfl
    | inr => split <;> rfl
  | succ d ih =>
    cases j with
    | zero => rw [at_zero,zero]
    | succ j =>
      rw [step]
      cases eq : (C.move s).value with
      | inl => simp only [Actor.compile,eq,pad]
      | inr r =>
        by_cases yes : r.cost = 1
        · have red : pad (j+1) (C.compile (d+1) s) = idleSteps (C.compile (d+1) s) (j+1) := by
            rw [Actor.compile,eq]
            simp only [pad,ite_eq_left yes]
          rw [red,idleSteps] at budget ⊢
          simp only [yes,ne_eq,Nat.succ_ne_zero,not_false_eq_true,and_self,ite_true,Nat.add_sub_cancel]
          refine congrArg (Strategy.ask (skip m)) (funext fun y ↦ ?_)
          have h := budget y
          have shrink := shorter C s (unpad j h)
          have back : pad j (C.compile d s) = idleSteps (C.compile (d+1) s) j := by
            rw [shrink,Actor.compile,eq]
            simp only [pad,ite_eq_left yes]
          rw [ih j s (back.symm ▸ h),back]
        simp only [Actor.compile,eq,pad,yes,false_and,
          ite_false,Nat.add_sub_cancel] at budget ⊢
        exact congrArg (Strategy.ask r) (funext fun y ↦ ih _ _ (budget y))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay

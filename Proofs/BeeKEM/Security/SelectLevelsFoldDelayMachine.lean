module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayOrdered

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

def waiting (k : Nat) : Bool ⊕ Request (User m) → Bool
  | .inl _ => false
  | .inr r => decide (r.cost = 1 ∧ k ≠ 0)

variable (k : Nat) (C : Actor (User m) R σ)

def machine : Actor (User m) R (Nat × σ) where
  boot y :=
    let out := C.boot y
    ⟨(k,out.value),out.steps+2⟩
  move st :=
    let out := C.move st.2
    ⟨if waiting st.1 out.value then .inr (skip m) else out.value,out.steps+6⟩
  resume st y :=
    let out := C.move st.2
    if waiting st.1 out.value then ⟨(st.1-1,st.2),out.steps+8⟩
    else
      let h := C.resume st.2 y
      ⟨(st.1-1,h.value),out.steps+h.steps+8⟩

theorem shorter (s : σ) (ok : (C.compile (d+1) s).Within d) :
    C.compile d s = C.compile (d+1) s := by
  induction d generalizing s with
  | zero =>
    rw [Actor.compile] at ok
    rw [Actor.compile,Actor.compile]
    cases h : (C.move s).value with
    | inl => rfl
    | inr => rw [h] at ok; contradiction
  | succ d ih =>
    rw [Actor.compile] at ok
    rw [Actor.compile,Actor.compile]
    cases h : (C.move s).value with
    | inl => rfl
    | inr r =>
      rw [h] at ok
      exact congrArg (Strategy.ask r) (funext fun y ↦ ih _ (ok y))

theorem unpad [Nonempty R] (ok : (idleSteps a k).Within d) : a.Within d := by
  induction k generalizing d with
  | zero => exact ok
  | succ k ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      have more := ok.mono (Nat.le_succ _)
      rw [idleSteps] at more
      exact ih (more (Classical.choice (inferInstance : Nonempty R)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay

module

public import Proofs.BeeKEM.Security.SelectLevelsEndFilterGate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.EndFilter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
variable {U Y σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (F : Test U) (C : Actor U Y σ)

def output (s : Observe.State U) : Bool ⊕ Request U → Tick (Bool ⊕ Request U)
  | .inr r => ⟨.inr r,2⟩
  | .inl b =>
    let a := F (snapshot s b)
    ⟨.inl (b && a.value),a.steps + Cost.scanBound s.logRev.length 4 + 7⟩

def next (s : Observe.State U) : Bool ⊕ Request U → Tick (Observe.State U)
  | .inl _ => ⟨s,1⟩
  | .inr r => Observe.step s r

def machine : Actor U Y (Observe.State U × σ) where
  boot y :=
    let a := C.boot y
    ⟨(Observe.start,a.value),a.steps+4⟩
  move w :=
    let a := C.move w.2
    let z := output F w.1 a.value
    ⟨z.value,a.steps+z.steps+3⟩
  resume w y :=
    let a := C.move w.2
    let z := next w.1 a.value
    let b := C.resume w.2 y
    ⟨(z.value,b.value),a.steps+z.steps+b.steps+6⟩

theorem compile (d : Nat) (s : Observe.State U) (x : σ) :
    (machine F C).compile d (s,x) = gate F s (C.compile d x) := by
  induction d generalizing s x with
  | zero =>
    simp only [Actor.compile,machine]
    cases (C.move x).value with
    | inl => rfl
    | inr => rfl
  | succ d ih =>
    rw [Actor.compile,Actor.compile]
    change (match (output F s (C.move x).value).value with
      | .inl b => Strategy.stop b
      | .inr r => Strategy.ask r (fun y ↦ (machine F C).compile d
        ((next s (C.move x).value).value,(C.resume x y).value))) = _
    cases (C.move x).value with
    | inl => rfl
    | inr => simp only [gate,output,next,ih]

theorem realizes (d : Nat) : (machine F C).player d = wrap F (C.player d) :=
  funext fun y ↦ compile F C d Observe.start (C.boot y).value

variable {F C} {st : Observe.State U × σ} {r : Request U}

theorem sent (go : ((machine F C).move st).value = .inr r) :
    (C.move st.2).value = .inr r := by
  change (output F st.1 (C.move st.2).value).value = .inr r at go
  cases eq : (C.move st.2).value with
  | inl => simp [eq,output] at go
  | inr => rwa [eq,output] at go

theorem reached (seen : (machine F C).Reached d st) :
    C.Reached d st.2 ∧ Observe.Sized st.1 d := by
  induction seen with
  | start y => exact ⟨.start y,Observe.sized_start⟩
  | @after i w req _ go y ih =>
    have ask := sent go
    refine ⟨.after ih.1 ask y,?_⟩
    change Observe.Sized (next w.1 (C.move w.2).value).value (i+1)
    rw [ask,next]
    exact ih.2.step req

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.EndFilter

module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysMask

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Veil (Cache record)

abbrev State (U : Type) [DecidableEq U] (P : Suite) (σ : Type) := Observe.State U × Cache U P × σ

variable (p : Rule U) (C : Actor U (Response U P n) σ)

def charge (d : Observe.State U) : Bool ⊕ Request U → Nat
  | .inr (.compromise x) => (p d x).steps
  | _ => 1

def pair (d : Observe.State U) (g : Cache U P) (y : Response U P n) :
    Bool ⊕ Request U → Cache U P × Response U P n
  | .inl _ => (g,y)
  | .inr r => (record g (send p d r) y,answer p d g r y)

def shift (d : Observe.State U) : Bool ⊕ Request U → Observe.State U
  | .inl _ => d
  | .inr r => advance p d r

def machine : Actor U (Response U P n) (State U P σ) where
  boot y :=
    let t := C.boot y
    ⟨(Observe.start,none,t.value),t.steps+5⟩
  move s :=
    let a := C.move s.2.2
    ⟨a.value.map id (send p s.1),a.steps + charge p s.1 a.value + 6⟩
  resume s y :=
    let a := C.move s.2.2
    let v := pair p s.1 s.2.1 y a.value
    let t := C.resume s.2.2 v.2
    ⟨(shift p s.1 a.value,v.1,t.value),
      a.steps + 2 * charge p s.1 a.value + Cost.scanBound s.1.logRev.length 12 + t.steps + 55⟩

theorem compile (q : Nat) (d : Observe.State U) (g : Cache U P) (s : σ) :
    (machine p C).compile q (d,g,s) = route p d g (C.compile q s) := by
  induction q generalizing d g s with
  | zero =>
    simp only [Actor.compile,machine]
    cases (C.move s).value <;> rfl
  | succ q ih =>
    rw [Actor.compile,Actor.compile]
    change (match (C.move s).value.map id (send p d) with
      | .inl b => Strategy.stop b
      | .inr r => Strategy.ask r (fun y ↦ (machine p C).compile q
        (shift p d (C.move s).value,(pair p d g y (C.move s).value).1,
          (C.resume s (pair p d g y (C.move s).value).2).value))) = _
    cases (C.move s).value with
    | inl => rfl
    | inr => simp only [Sum.map_inr,pair,shift,ih,route]

theorem realizes (q : Nat) : (machine p C).player q = run p (C.player q) :=
  funext fun y ↦ compile p C q Observe.start none (C.boot y).value

variable {p C} {st : State U P σ} {r : Request U}

theorem sent (go : ((machine p C).move st).value = .inr r) :
    ∃ t, (C.move st.2.2).value = .inr t ∧ send p st.1 t = r := by
  change (C.move st.2.2).value.map id (send p st.1) = .inr r at go
  cases eq : (C.move st.2.2).value with
  | inl => simp [eq] at go
  | inr a => exact ⟨a,rfl,by simpa [eq] using go⟩

theorem reached (seen : (machine p C).Reached d st) :
    C.Reached d st.2.2 ∧ Observe.Sized st.1 d := by
  induction seen with
  | start y => exact ⟨.start y,Observe.sized_start⟩
  | @after i w req _ go y ih =>
    obtain ⟨t,h,_⟩ := sent go
    refine ⟨.after ih.1 h (pair p w.1 w.2.1 y (C.move w.2.2).value).2,?_⟩
    change Observe.Sized (shift p w.1 (C.move w.2.2).value) (i+1)
    rw [h,shift]
    exact ih.2.step _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

module

public import Proofs.BeeKEM.Security.SelectLevelsInstantScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Reserve (Policy skip)

abbrev State (U : Type) [DecidableEq U] (P : Suite) (σ : Type) := Option U × Veil.Cache U P × σ

variable (p : Rule U) (C : Actor U (Response U P n) σ)

def pair (d : Option U) (g : Veil.Cache U P) (y : Response U P n) :
    Bool ⊕ Request U → State U P (Response U P n)
  | .inl _ => (none,g,y)
  | .inr r => (pending p r y,Veil.record g (send d r) y,answer d g r y)

def machine (Q : Nat) : Actor U (Response U P n) (State U P σ) where
  boot y :=
    let t := C.boot y
    ⟨(none,none,t.value),t.steps+5⟩
  move s :=
    let a := C.move s.2.2
    ⟨a.value.map id (send s.1),a.steps+12⟩
  resume s y :=
    let a := C.move s.2.2
    let v := pair p s.1 s.2.1 y a.value
    let t := C.resume s.2.2 v.2.2
    ⟨(v.1,v.2.1,t.value),a.steps+Cost.scanBound Q 12+t.steps+64⟩

theorem compile (Q q : Nat) (d : Option U) (g : Veil.Cache U P) (s : σ) :
    (machine p C Q).compile q (d,g,s) = route p d g (C.compile q s) := by
  induction q generalizing d g s with
  | zero =>
    simp only [Actor.compile,machine]
    cases (C.move s).value <;> rfl
  | succ q ih =>
    rw [Actor.compile,Actor.compile]
    let v := fun y : Response U P n ↦ pair p d g y (C.move s).value
    change (match (C.move s).value.map id (send d) with
      | .inl b => Strategy.stop b
      | .inr r => Strategy.ask r (fun y ↦ (machine p C Q).compile q
        ((v y).1,(v y).2.1,(C.resume s (v y).2.2).value))) = _
    unfold v
    cases (C.move s).value with
    | inl => rfl
    | inr => simp only [Sum.map_inr,pair,ih,route]

def compiled (fill : P.SK) (q : Nat) :=
  machine p (Redact.machine fill 1 (EndFilter.machine (Veil.test 1) C)) q

theorem code (fill : P.SK) (q : Nat) :
    (compiled p C fill q).player q = wrap fill p (C.player q) := by
  have eq (B : Actor U (Response U P n) (Redact.Memory U P n (Observe.State U × σ))) :
      (machine p B q).player q = fun y ↦ route p none none (B.player q y) :=
    funext fun y ↦ compile p B q q none none (B.boot y).value
  rw [compiled,eq,Redact.code,EndFilter.realizes]
  rfl

variable {p C} {st : State U P σ} {r : Request U} {Q : Nat}

theorem sent (go : ((machine p C Q).move st).value = .inr r) :
    ∃ t, (C.move st.2.2).value = .inr t ∧ send st.1 t = r := by
  change (C.move st.2.2).value.map id (send st.1) = .inr r at go
  cases eq : (C.move st.2.2).value with
  | inl => simp [eq] at go
  | inr a => exact ⟨a,rfl,by simpa [eq] using go⟩

theorem reached (seen : (machine p C Q).Reached d st) :
    C.Reached d st.2.2 := by
  induction seen with
  | start y => exact .start y
  | @after i w req _ go y ih =>
    obtain ⟨t,h,_⟩ := sent go
    exact .after ih h (pair p w.1 w.2.1 y (C.move w.2.2).value).2.2

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant

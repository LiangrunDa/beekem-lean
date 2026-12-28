module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyTouch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

abbrev Memory (P : Suite) (σ : Type) := List P.PK × σ

variable (fill : P.SK) (k b : Nat) (C : Actor U (Response U P n) σ)

def pair (history : List P.PK) (y : Response U P n) :
    Bool ⊕ Request U → List P.PK × Response U P n
  | .inl _ => (history,y)
  | .inr r => (history ++ names k r y,respond fill k b history r y)

theorem size (history : List P.PK) (y : Response U P n) (a : Bool ⊕ Request U) :
    (pair fill k b history y a).1.length ≤ history.length + k := by
  cases a with
  | inl => exact Nat.le_add_right _ _
  | inr r =>
    simp only [pair,List.length_append,take_keys,List.length_take]
    exact Nat.add_le_add_left (min_le_left _ _) _

def charge (l : Nat) := Cost.scanBound l (Cost.scanBound l 32)

def machine : Actor U (Response U P n) (Memory P σ) where
  boot y := ⟨([],(C.boot y).value),(C.boot y).steps+5⟩
  move s := C.move s.2
  resume s y :=
    let a := C.move s.2
    let v := pair fill k b s.1 y a.value
    let t := C.resume s.2 v.2
    ⟨(v.1,t.value),a.steps + charge (s.1.length+k+b) + t.steps + 32⟩

theorem compile (q : Nat) (history : List P.PK) (s : σ) :
    (machine fill k b C).compile q (history,s) = adapt fill k b history (C.compile q s) := by
  induction q generalizing history s with
  | zero => rfl
  | succ q ih =>
    rw [Actor.compile,Actor.compile]
    change (match (C.move s).value with
      | .inl a => Strategy.stop a
      | .inr r => Strategy.ask r (fun y ↦ (machine fill k b C).compile q
        ((pair fill k b history y (C.move s).value).1,
          (C.resume s (pair fill k b history y (C.move s).value).2).value))) = _
    cases (C.move s).value with
    | inl => rfl
    | inr => simp only [pair,ih,adapt]

theorem code (q : Nat) : (machine fill k b C).player q = player fill k b (C.player q) :=
  funext fun y ↦ compile fill k b C q [] (C.boot y).value

variable {fill k b C}

theorem reached {st : Memory P σ} (seen : (machine fill k b C).Reached d st) :
    C.Reached d st.2 ∧ st.1.length ≤ d*k := by
  induction seen with
  | start y => exact ⟨.start y,Nat.zero_le _⟩
  | @after i w req _ go y ih =>
    refine ⟨.after ih.1 go (pair fill k b w.1 y (C.move w.2).value).2,?_⟩
    rw [Nat.succ_mul]
    exact (size fill k b w.1 y (C.move w.2).value).trans (Nat.add_le_add_right ih.2 k)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey

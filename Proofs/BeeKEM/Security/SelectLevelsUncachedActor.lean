module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedWitness

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open FirstKey (names)

abbrev Lists (P : Suite) := List P.PK × List P.PK
abbrev Memory (P : Suite) (σ : Type) := Lists P × σ

variable (fill : P.SK) (c k b : Nat) (C : Actor U (Response U P n) σ)

def pair (l : Lists P) (y : Response U P n) :
    Bool ⊕ Request U → Lists P × Response U P n
  | .inl _ => (l,y)
  | .inr r => ((Collect.advance c l.1 r y,l.2 ++ missing l.1 (names k r y)),
      respond fill k b l.1 l.2 r y)

theorem size (l : Lists P) (y : Response U P n) (a : Bool ⊕ Request U) :
    (pair fill c k b l y a).1.1.length ≤ l.1.length + 1 ∧
    (pair fill c k b l y a).1.2.length ≤ l.2.length + k := by
  cases a with
  | inl => exact ⟨Nat.le_succ _,Nat.le_add_right _ _⟩
  | inr r =>
    simp only [pair,Collect.advance,List.length_append]
    constructor
    · split
      · exact Nat.le_succ _
      · exact le_rfl
    refine Nat.add_le_add_left ((List.length_filter_le ..).trans ?_) _
    rw [FirstKey.take_keys,List.length_take]
    exact min_le_left _ _

def charge (l : Nat) := Cost.scanBound l (Cost.scanBound l 48)

def machine : Actor U (Response U P n) (Memory P σ) where
  boot y := ⟨(([],[]),(C.boot y).value),(C.boot y).steps+7⟩
  move s := C.move s.2
  resume s y :=
    let a := C.move s.2
    let v := pair fill c k b s.1 y a.value
    let t := C.resume s.2 v.2
    ⟨(v.1,t.value),a.steps + charge (s.1.1.length+s.1.2.length+c+k+b) + t.steps + 48⟩

theorem compile (q : Nat) (l : Lists P) (s : σ) :
    (machine fill c k b C).compile q (l,s) = adapt fill c k b l.1 l.2 (C.compile q s) := by
  induction q generalizing l s with
  | zero => rfl
  | succ q ih =>
    rw [Actor.compile,Actor.compile]
    change (match (C.move s).value with
      | .inl a => Strategy.stop a
      | .inr r => Strategy.ask r (fun y ↦ (machine fill c k b C).compile q
        ((pair fill c k b l y (C.move s).value).1,
          (C.resume s (pair fill c k b l y (C.move s).value).2).value))) = _
    cases (C.move s).value with
    | inl => rfl
    | inr => simp only [pair,ih,adapt]

theorem code (q : Nat) : (machine fill c k b C).player q = player fill c k b (C.player q) :=
  funext fun y ↦ compile fill c k b C q ([],[]) (C.boot y).value

variable {fill c k b C}

theorem reached {st : Memory P σ} (seen : (machine fill c k b C).Reached d st) :
    C.Reached d st.2 ∧ st.1.1.length ≤ d ∧ st.1.2.length ≤ d*k := by
  induction seen with
  | start y => exact ⟨.start y,le_rfl,Nat.zero_le _⟩
  | @after i w req _ go y ih =>
    obtain ⟨one,two⟩ := size fill c k b w.1 y (C.move w.2).value
    refine ⟨.after ih.1 go (pair fill c k b w.1 y (C.move w.2).value).2,
      one.trans (Nat.succ_le_succ ih.2.1),?_⟩
    rw [Nat.succ_mul]
    exact two.trans (Nat.add_le_add_right ih.2.2 k)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

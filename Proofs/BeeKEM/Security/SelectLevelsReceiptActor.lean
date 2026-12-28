module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptPrefix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Instant (Exact Strict PrivateTips)
open Collect (Bag)

variable (C : Actor U (Response U P n) σ)

def input (g : Veil.Cache U P) (l : Bag P) (y : Packet U P n) :
    Bool ⊕ Request U → State U P (Response U P n)
  | .inl _ => (g,l,y.1)
  | .inr r => unpack g l r y

def receiver (Q : Nat) : Actor U (Packet U P n) (State U P σ) where
  boot y := ⟨(none,y.2,(C.boot y.1).value),(C.boot y.1).steps+4⟩
  move s := C.move s.2.2
  resume s y :=
    let a := C.move s.2.2
    let v := input s.1 s.2.1 y a.value
    let t := C.resume s.2.2 v.2.2
    ⟨(v.1,v.2.1,t.value),a.steps+Cost.scanBound Q 12+t.steps+64⟩

theorem compile (Q q : Nat) (g : Veil.Cache U P) (l : Bag P) (s : σ) :
    (receiver C Q).compile q (g,l,s) = receive g l (C.compile q s) := by
  induction q generalizing g l s with
  | zero => rfl
  | succ q ih =>
    rw [Actor.compile,Actor.compile]
    let v := fun y : Packet U P n ↦ input g l y (C.move s).value
    change (match (C.move s).value with
      | .inl b => Strategy.stop b
      | .inr r => Strategy.ask r (fun y ↦ (receiver C Q).compile q
        ((v y).1,(v y).2.1,(C.resume s (v y).2.2).value))) = _
    unfold v
    cases (C.move s).value with
    | inl => rfl
    | inr => simp only [input,ih,receive]

theorem code (q : Nat) : (receiver C q).player q = convert (C.player q) :=
  funext fun y ↦ compile C q q none y.2 (C.boot y.1).value

variable {C} {st : State U P σ} {Q : Nat}

theorem reached (seen : (receiver C Q).Reached d st) : C.Reached d st.2.2 := by
  induction seen with
  | start y => exact .start y.1
  | @after i w req _ go y ih =>
    exact .after (req := req) ih go (input w.1 w.2.1 y (C.move w.2.2).value).2.2

theorem within (old : C.Within q u) : (receiver C q).Within q (Instant.price q u) := by
  constructor
  · intro y
    have h := old.boot y.1
    simp only [Instant.price,receiver]
    omega
  · intro i st seen lt
    have h := old.move _ _ (reached seen) lt
    simp only [Instant.price,receiver]
    omega
  intro i st r seen lt go y
  have h := old.move _ _ (reached seen) lt.le
  have g := old.resume _ _ r (reached seen) lt go (input st.1 st.2.1 y (C.move st.2.2).value).2.2
  simp only [Instant.price,receiver]
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

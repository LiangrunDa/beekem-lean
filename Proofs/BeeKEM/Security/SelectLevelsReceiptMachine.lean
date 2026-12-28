module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptCompare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Instant (Exact Strict PrivateTips)
open Collect (Bag)

open Instant (pending)
abbrev Stage (U : Type) (P : Suite) (n : Nat) (σ : Type) :=
  Nat × σ × Option (U × Response U P n)

variable (p : Instant.Rule U) (C : Actor U (Packet U P n) σ)

def order : Stage U P n σ → Bool ⊕ Request U
  | (_,_,some (x,_)) => .inr (.compromise x)
  | (0,s,none) => .inl (Actor.final (C.move s).value)
  | (_+1,s,none) => (C.move s).value.map id clean

def respond (s : σ) (q : Nat) (z : Packet U P n) : Tick (Stage U P n σ) :=
  let a := C.resume s z
  ⟨(q,a.value,none),a.steps⟩

def advance (st : Stage U P n σ) (z : Response U P n) : Tick (Stage U P n σ) :=
  match st with
  | (0,_,_) => ⟨st,0⟩
  | (d+1,s,some (_,y)) => respond C s d (y,Collect.learn [] z)
  | (d+1,s,none) =>
    match (C.move s).value with
    | .inl _ => ⟨st,0⟩
    | .inr r =>
      match pending p (clean r) z with
      | none => respond C s d (z,[])
      | some x => ⟨(d+1,s,some (x,z)),0⟩

def machine (q : Nat) (l : Bag P) : Actor U (Response U P n) (Stage U P n σ) where
  boot y :=
    let h := C.boot (y,l.reverse)
    ⟨(q,h.value,none),h.steps+Cost.scanBound l.length 2+6⟩
  move st := ⟨order C st,(C.move st.2.1).steps+8⟩
  resume st z :=
    let h := advance p C st z
    ⟨h.value,(C.move st.2.1).steps+h.steps+32⟩

variable (q : Nat) (l : Bag P)

theorem waiting (d j : Nat) (s : σ) (x : U) (y : Response U P n) :
    (machine p C q l).compile (j+1) (d+1,s,some (x,y)) =
      .ask (.compromise x) (fun z ↦ (machine p C q l).compile j
        (d,(C.resume s (y,Collect.learn [] z)).value,none)) := by
  rw [Actor.compile]
  rfl

theorem compiled (j d : Nat) (s : σ) (room : 2*d ≤ j) :
    (machine p C q l).compile j (d,s,none) = restore p (C.compile d s) := by
  induction d generalizing j s with
  | zero =>
    cases j <;> rw [Actor.compile,Actor.compile] <;> rfl
  | succ d ih =>
    obtain _|_|j := j
    · omega
    · omega
    rw [Actor.compile,Actor.compile]
    change (match (C.move s).value.map id clean with
      | .inl b => Strategy.stop b
      | .inr r => Strategy.ask r (fun z ↦ (machine p C q l).compile (j+1)
        (advance p C (d+1,s,none) z).value)) = _
    cases go : (C.move s).value with
    | inl => rfl
    | inr r =>
      rw [Sum.map_inr,restore]
      apply congrArg (Strategy.ask (clean r))
      funext z
      simp only [advance,go]
      cases pending p (clean r) z with
      | none => exact ih (j+1) _ (by omega)
      | some x =>
        rw [waiting]
        exact congrArg (Strategy.ask (.compromise x)) (funext fun _ ↦ ih j _ (by omega))

theorem player_code : (machine p C q l).player (2*q) = body p (C.player q) l :=
  funext fun y ↦ compiled p C q l _ q (C.boot (y,l.reverse)).value le_rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

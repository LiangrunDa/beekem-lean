module

public import Proofs.BeeKEM.Security.LiveStop
public import Proofs.BeeKEM.Security.SelectCostActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Stop

open Wide.Select.Meter (Actor)
open Cost (Tick)

variable {U R σ : Type} (b : Bool) (C : Actor U R σ)

def check (b : Bool) (d : Nat) (a : Bool ⊕ Request U) : Bool ⊕ Request U :=
  match d, a with
  | _+1, .inr r => if blocks r then .inl b else .inr r
  | _, v => v

theorem forward {d : Nat} {a : Bool ⊕ Request U} {r : Request U}
    (sent : check b d a = .inr r) : a = .inr r := by
  cases d with
  | zero => cases a <;> exact sent
  | succ d =>
    cases a with
    | inl => exact sent
    | inr =>
      rw [check] at sent
      split at sent
      · contradiction
      · exact sent

def code (q : Nat) : Actor U R (Nat × σ) where
  boot y := let a := C.boot y; ⟨(q,a.value),a.steps+2⟩
  move s := let a := C.move s.2; ⟨check b s.1 a.value,a.steps+5⟩
  resume s y := let a := C.resume s.2 y; ⟨(s.1-1,a.value),a.steps+3⟩

theorem compile (q d : Nat) (s : σ) :
    (code b C q).compile d (d,s) = clip b (C.compile d s) := by
  induction d generalizing s with
  | zero =>
    simp only [Actor.compile,code,clip,check]
  | succ d ih =>
    rw [Actor.compile, Actor.compile]
    change (match check b (d+1) (C.move s).value with
      | .inl v => Strategy.stop v
      | .inr r => Strategy.ask r (fun y ↦ (code b C q).compile d (d,(C.resume s y).value))) = _
    cases h : (C.move s).value with
    | inl v => rfl
    | inr r =>
      by_cases test : blocks r = true
      · simp only [check,test,↓reduceIte,clip]
      · simp only [check,test,Bool.false_eq_true,↓reduceIte,clip,ih]

theorem realizes (q : Nat) : (code b C q).player q = player b (C.player q) := by
  funext y
  exact compile b C q q (C.boot y).value

theorem never (q : Nat) : Wide.NeverCompromise ((code b C q).player q) := by
  rw [realizes]
  exact only b _

theorem reached {q d : Nat} {s : Nat × σ}
    (r : (code b C q).Reached d s) : C.Reached d s.2 := by
  induction r with
  | start y => exact Actor.Reached.start y
  | after prior sent y ih => exact Actor.Reached.after ih (forward b sent) y

variable {C} {q u : Nat}

theorem within (ok : C.Within q u) : (code b C q).Within q (u+5) := by
  constructor
  · exact fun y ↦ Nat.add_le_add (ok.boot y) (by decide)
  · exact fun d s seen len ↦ Nat.add_le_add_right (ok.move d _ (reached b C seen) len) _
  · exact fun d s r seen len sent y ↦ Nat.add_le_add
      (ok.resume d _ r (reached b C seen) len (forward b sent) y) (by decide)

end Proofs.BeeKEM.Security.Live.Stop

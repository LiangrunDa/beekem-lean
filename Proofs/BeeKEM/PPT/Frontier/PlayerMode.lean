module

public import Proofs.BeeKEM.PPT.Frontier.Protocol

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Select.Meter (Actor)

def present (w : Word) : Word := pair [true] w
def absent : Word := pair [] []

def maybeCode {X : Type} (e : X → Word) : Option X → Word
  | none => absent
  | some x => present (e x)

def modeState {X : Type} (e : X → Word) : Option (Nat × X) → Word :=
  maybeCode (fun a : Nat × X ↦ pair (encUnary a.1) (e a.2))

def command {U : Type} (req : Request U → Word) : Bool ⊕ Request U → Bool × Bool × Word
  | .inl b => (true,b,[])
  | .inr r => (false,false,req r)

theorem command_action {Y : Type} (t : Trial Y) (x : Bool ⊕ Request t.U) :
    command t.request x = t.action x := by
  cases x <;> rfl

def wrapDriver (c : Bool) (A : Driver) : Driver where
  boot x := present (pair (left x) (A.boot (right x)))
  move x :=
    if left x = [true] then
      let data := right x
      if c then
        if (left data).length = 0 then (true,true,[])
        else
          let act := A.move (right data)
          if act.1 then (true,true,[]) else act
      else A.move (right data)
    else (true,false,[])
  resume x :=
    if left x.1 = [true] then
      if left x.2 = [true] then
        let data := right x.1
        let rem := encUnary ((left data).length - 1)
        present (pair rem (A.resume (right data,right x.2)))
      else absent
    else absent

@[fun_prop] theorem present_time {X : Type} {enc : X ↪ Word} {w : X → Word}
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ present (w x)) enc encBits :=
  pair_time (.const [true]) hw

theorem wrapDriver_time (c : Bool) {A : Driver} (time : A.Time) : (wrapDriver c A).Time where
  boot := present_time (pair_time (left_time id') (time.boot.comp (right_time id')))
  move := by
    have state := ComputableInPolyTime.id' (encIn := encBits)
    have live := (left_time state).decide_eq' (.const [true])
    have data := right_time state
    have exhausted := (length_bits.comp (left_time data)).decide_eq' (.const 0)
    have act := time.move.comp (right_time data)
    have stop : ComputableInPolyTime (fun _ ↦ (true,true,([] : Word)))
        encBits (encProd encBool (encProd encBool encBits)) := .const _
    have audit := exhausted.ite_decide stop (act.fst'.ite stop act)
    cases c
    · exact live.ite_decide act (.const (true,false,[]))
    · exact live.ite_decide audit (.const (true,false,[]))
  resume := by
    have state := ComputableInPolyTime.fst encBits encBits
    have answer := ComputableInPolyTime.snd encBits encBits
    have live := (left_time state).decide_eq' (.const [true])
    have ok := (left_time answer).decide_eq' (.const [true])
    have data := right_time state
    have rem := unary_sub' (length_bits.comp (left_time data)) (.const 1)
    have toBits : ComputableInPolyTime (fun i ↦ encUnary i) encUnary encBits :=
      of_eq fun _ ↦ rfl
    have next := time.resume.comp ((right_time data).prod (right_time answer))
    exact live.ite_decide (ok.ite_decide
      (present_time (pair_time (toBits.comp rem) next)) (.const absent)) (.const absent)

variable {P : Suite} {M n : Nat} {σ : Type} {A : Driver}
    (c : Bool) (V : Actor.Code P M n σ) (d : Nat) (e : σ → Word)

theorem wrapDriver_boot (y : Phase.Answer (User M) P n) (w : Word)
    (ok : A.boot w = e (V.boot y).value) :
    (wrapDriver c A).boot (pair (encUnary d) w) =
      modeState e ((Guarded.player (Guarded.mode c V d)).boot (some y)).value := by
  simp only [wrapDriver, left_pair, right_pair, ok]
  rfl

theorem wrapDriver_move (req : Request (User M) → Word) (x : Option (Nat × σ))
    (ok : ∀ i s, x = some (i,s) → A.move (e s) = command req (V.move s).value) :
    (wrapDriver c A).move (modeState e x) =
      command req ((Guarded.player (Guarded.mode c V d)).move x).value := by
  rcases x with _ | ⟨i,s⟩
  · simp only [wrapDriver, modeState, maybeCode, absent, left_pair]
    rfl
  simp only [wrapDriver, modeState, maybeCode, present, left_pair, right_pair, ite_true, ok i s rfl,
    encUnary_apply, List.length_replicate]
  cases c
  · rfl
  · simp only [Guarded.player, Guarded.mode, Compile.Track.move, ite_true]
    split
    · rfl
    · cases (V.move s).value <;> rfl

theorem wrapDriver_resume (resp : Phase.Answer (User M) P n → Word)
    (x : Option (Nat × σ)) (y : Option (Phase.Answer (User M) P n)) (r : Request (User M))
    (asked : ((Guarded.player (Guarded.mode c V d)).move x).value = .inr r)
    (ok : ∀ i s u, x = some (i,s) → y = some u → (V.move s).value = .inr r →
      A.resume (e s,resp u) = e (V.resume s u).value) :
    (wrapDriver c A).resume (modeState e x,maybeCode resp y) =
      modeState e ((Guarded.player (Guarded.mode c V d)).resume x y).value := by
  rcases x with _ | ⟨i,s⟩
  · contradiction
  cases y with
  | none =>
    simp only [wrapDriver, modeState, maybeCode, present, absent, left_pair, ite_true]
    rfl
  | some u =>
    have request : (V.move s).value = .inr r := by
      cases c
      · exact asked
      · exact Compile.Track.request V (s := (i,s)) asked
    simp only [wrapDriver, modeState, maybeCode, present, left_pair, right_pair, ite_true,
      encUnary_apply, List.length_replicate, ok i s u rfl rfl request]
    rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

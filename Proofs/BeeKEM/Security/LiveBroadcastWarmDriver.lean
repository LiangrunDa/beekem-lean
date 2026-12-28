module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmPicker

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}
namespace Driver

open Cost (Tick)
open Dynamic.Picker (Memory)

variable {u j : Nat}
abbrev Next (P : Suite) (a : User m) := List (Pair P) → Tick (Code P a)
abbrev History (P : Suite) (m n : Nat) := List (Response (User m) P (n+1))
abbrev Store (P : Suite) (m n : Nat) := Machine.State (User m) (Response (User m) P (n+1))

inductive Phase (P : Suite) (m : Nat)
  | abort
  | create (a : User m) (next : Next P a)
  | post (a : User m) (j : Nat) (next : Next P a)
  | snapshot (a : User m) (j : Nat) (next : Next P a)
  | send (a : User m) (z : Outcome a)

abbrev State (P : Suite) (m n : Nat) := Phase P m × Store P m n

def standby (p : Phase P m) (ys : History P m n) : State P m n :=
  (p,⟨true,[],ys⟩)

variable (C : Program P m)

def begin : Response (User m) P (n+1) → Tick (State P m n)
  | .inl (.ready pk) =>
    ⟨standby (.create C.founder (C.start pk)) [.inl (.ready pk)],5⟩
  | y => ⟨standby .abort [y],2⟩

def routine (n : Nat) (z : Outcome a) := z.routine P n C.vote

def move : State P m n → Tick (Bool ⊕ Request (User m))
  | (.abort,_) => ⟨.inl false,3⟩
  | (.create b _,_) => ⟨.inr (.create b []),4⟩
  | (.post b _ _,_) => ⟨.inr (.update b),4⟩
  | (.snapshot b _ _,_) => ⟨.inr (.compromise b),4⟩
  | (.send _ z,s) =>
    let cmd := (Machine.code (routine C n z)).move s
    ⟨cmd.value,cmd.steps+3⟩

def prepare (q : Nat) := (q+2)*(q+2)*16

def dispatch (d : Nat) (ys : History P m n) : Code P a → Tick (State P m n)
  | .finish entry =>
    let z : Outcome a := ⟨d,entry⟩
    let ready := Machine.enter (routine C n z) true (z.rest d) ys
    ⟨(.send a z,ready.value),prepare z.stage.budget+ready.steps+6⟩
  | .again next fee =>
    ⟨standby (.post a (d+1) (fun zs ↦ ⟨next zs,fee zs⟩)) ys,5⟩

def resume (state : State P m n) (y : Response (User m) P (n+1)) : Tick (State P m n) :=
  let ys := state.2.seen
  match state.1 with
  | .abort => ⟨standby .abort (ys ++ [y]),ys.length+4⟩
  | .create b next => ⟨standby (.post b 0 next) (ys ++ [y]),ys.length+5⟩
  | .post b p next => ⟨standby (.snapshot b p next) (ys ++ [y]),ys.length+5⟩
  | .snapshot _ p next =>
    let stop := next (inspect y)
    let z := dispatch C p (ys ++ [y]) stop.value
    ⟨z.value, ys.length + stop.steps + z.steps + 6⟩
  | .send b z =>
    let c := (Machine.code (routine C n z)).resume state.2 y
    ⟨(.send b z,c.value), c.steps+3⟩

def actor (n : Nat) : Meter.Actor.Code P m (n+1) (State P m n) :=
  ⟨begin C, move C, resume C⟩

end Driver
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

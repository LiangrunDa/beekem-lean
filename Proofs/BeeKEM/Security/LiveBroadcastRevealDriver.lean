module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealKit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

namespace Driver

open Common.Route (Initial)
open Cost (Tick)
open Proofs.BeeKEM.Security.Batch (Pair)

variable {u r l : Nat}

inductive Phase (P : Suite) (m n : Nat) where
  | abort
  | create (reg : Initial P m)
  | post (reg : Initial P m) (r d : Nat) (ls : Inbox P n)
  | snapshot (reg : Initial P m) (r d : Nat) (ls : Inbox P n)
  | reveal (reg : Initial P m) (r d : Nat) (ls : Inbox P n) (pending : List (Pair P))
  | send (who : User m) (z : Outcome who)

abbrev Store (P : Suite) (m n : Nat) := Warm.Driver.Store P m n
abbrev State (P : Suite) (m n : Nat) := Phase P m n × Store P m n
abbrev Reply (P : Suite) (m n : Nat) := Response (User m) P (n+1)

def wait (p : Phase P m n) (ys : Replies P m n) : State P m n := (p,⟨true,[],ys⟩)

def begin : Reply P m n → Tick (State P m n)
  | .inl (.ready keys) => ⟨wait (.create keys) [.inl (.ready keys)],5⟩
  | y => ⟨wait .abort [y],2⟩

variable (C : Program P n m)

def routine (z : Outcome a) := z.routine P n C.step.vote

def move : State P m n → Tick (Bool ⊕ Request (User m))
  | (.abort,_) => ⟨.inl false,3⟩
  | (.create _,_) => ⟨.inr (.create C.founder []),4⟩
  | (.post ..,_) => ⟨.inr (.update C.founder),4⟩
  | (.snapshot ..,_) => ⟨.inr (.compromise C.founder),4⟩
  | (.reveal _ _ d _ _,_) => ⟨.inr (.reveal C.founder (d+2)),6⟩
  | (.send _ z,s) =>
    let task := (Machine.code (routine C z)).move s
    ⟨task.value,task.steps+3⟩

def finish (pk : Initial P m) (d : Nat) (ls : Inbox P n) (ys : Replies P m n) :
    Tick (State P m n) :=
  let last := C.step.close pk ls
  let z : Outcome C.founder := ⟨d,last.value⟩
  let start := Machine.enter (routine C z) true (z.rest d) ys
  ⟨(.send C.founder z,start.value),last.steps + Warm.Driver.prepare z.stage.budget + start.steps + 8⟩

def dispatch (pk : Initial P m) (r d : Nat) (ls : Inbox P n) (ys : Replies P m n) :
    Tick (State P m n) :=
  match r with
  | 0 => finish C pk d ls ys
  | s+1 =>
    let act := C.step.more pk ls
    if act.value then ⟨wait (.post pk s (d+1) ls) ys,act.steps+5⟩
    else
      let end_ := finish C pk d ls ys
      ⟨end_.value,act.steps+end_.steps+5⟩

def resume (s : State P m n) (y : Reply P m n) : Tick (State P m n) :=
  let ys := s.2.seen
  match s.1 with
  | .abort => ⟨wait .abort (ys ++ [y]),ys.length+4⟩
  | .create pk => ⟨wait (.post pk C.step.limit 0 []) (ys ++ [y]),ys.length+5⟩
  | .post pk r d ls => ⟨wait (.snapshot pk r d ls) (ys ++ [y]),ys.length+5⟩
  | .snapshot pk r d ls =>
    ⟨wait (.reveal pk r d ls (Warm.inspect y)) (ys ++ [y]),ys.length+7⟩
  | .reveal pk r d ls pairs =>
    let step := dispatch C pk r d ((pairs,inspect y)::ls) ys
    ⟨step.value,step.steps+6⟩
  | .send who z =>
    let task := (Machine.code (routine C z)).resume s.2 y
    ⟨(.send who z,task.value),task.steps+3⟩

def actor : Meter.Actor.Code P m (n+1) (State P m n) := ⟨begin,move C,resume C⟩

end Driver
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

module

public import Proofs.BeeKEM.PPT.Frontier.PathFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Copies

variable {M Q H N : Nat} {P : Suite} {τ : Type}

abbrev Bank (P : Suite) (M Q : Nat) := Coord M Q → P.SK

def matchesKey (x : User M) (p : P.PK) (e : Live.Entry (User M) P) : Bool :=
  match e.msg with
  | .update y w _ => decide (y = x) && decide (w.personal = p)
  | _ => false

def label (Q : Nat) (x : User M) (v : Snapshot (User M) P) (p : P.PK) : Coord M Q :=
  match v.messages.find? (matchesKey x p) with
  | none => .inl x
  | some e => .inr (Repeated.slot Q e.id)

def bank (hh : 0 < H) (w : Draw P M Q H) : Bank P M Q
  | .inl x => (w.1 (Wide.init x)).2
  | .inr j => (w.1 (Wide.focus j ⟨0,hh⟩)).2

def reissue (u : Bank P M Q) (x : User M) (v : Snapshot (User M) P) : Snapshot (User M) P :=
  {v with held := (v.held.map Prod.fst).map fun p ↦ (p,u (label Q x v p))}

def reply (u : Bank P M Q) :
    Request (User M) → Response (User M) P N → Response (User M) P N
  | .compromise x, .inl (.snapshot v) => .inl (.snapshot (reissue u x v))
  | _, y => y

def adapt (u : Bank P M Q) :
    Strategy (User M) (Response (User M) P N) → Strategy (User M) (Response (User M) P N)
  | .stop b => .stop b
  | .ask r next => .ask r fun y ↦ adapt u (next (reply u r y))

def player (u : Bank P M Q) (A : Player P N M) : Player P N M := fun y ↦ adapt u (A y)

def actor (u : Bank P M Q) (C : Actor (User M) (Response (User M) P N) τ) :
    Actor (User M) (Response (User M) P N) τ :=
  {C with resume := fun s y ↦ match (C.move s).value with
    | .inl _ => C.resume s y
    | .inr r => C.resume s (reply u r y)}

def encode {F : Nat → Suite} {bits : Nat → Nat} (S : Setup F bits) (z : Nat)
    (u : Bank (F z) M Q) : Word :=
  arr fun i : Fin ((M+1)+(Q+1)) ↦ message S z (u (finSumFinEquiv.symm i))

end Copies

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

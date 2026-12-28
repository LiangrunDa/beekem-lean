module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}

open Cost (Tick)

inductive Code (P : Suite) (a : User m) where
  | finish (entry : End a)
  | again (next : List (Pair P) → Code P a) (fee : List (Pair P) → Nat)

namespace Code

def step (next : List (Pair P) → Tick (Code P a)) :=
  Code.again (fun held ↦ (next held).value) (fun held ↦ (next held).steps)

def erase : Code P a → Rule P a
  | .finish s => .finish s
  | .again next _ => .again (fun held ↦ (next held).erase)

def Within (u : Nat) : Code P a → Prop
  | .finish _ => True
  | .again next fee => ∀ held, fee held ≤ u ∧ (next held).Within u

end Code

structure Program (P : Suite) (m : Nat) where
  founder : User m
  start : Common.Route.Initial P m → List (Pair P) → Tick (Code P founder)
  vote : Bool → Bool

namespace Program

variable (C : Program P m)

def opening : Opening P m :=
  ⟨C.founder, fun keys held ↦ (C.start keys held).value.erase, C.vote⟩

structure Valid (q u : Nat) : Prop where
  fits : C.opening.Fits q
  speed : ∀ keys held, (C.start keys held).steps ≤ u ∧
    (C.start keys held).value.Within u

end Program
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

namespace Example

open Live.Growing Live.Growing.RepeatedRecovery
open Broadcast.CommonRound
open IdealSecret
variable {P : Suite} {p n : Nat} {xs : List (User m)} {w : Watch}
    {u : User m} {z : Public.Group (User m) P} {y : Query (User m)}

local notation "team" => a :: b :: xs
local notation "startOp" => Growing.RepeatedRecovery.target p xs.length

namespace Meter

open Live.Wave
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Syntax (BatchCase)

structure Decisions (P : Suite) (n m : Nat) where
  choose : (User m → P.PK) → Tick Bool
  vote : Bool → List (Response (User m) P n) → Tick Bool

variable (C : BatchCase m) (V : Decisions P n m)

def route (keys : User m → P.PK) : Bool := (V.choose keys).value

def judge (d : Bool) : Judge m P n := fun hs ↦ (V.vote d hs.reverse).value

inductive Work (m : Nat) where
  | queue (rs : List (Request (User m))) (us : List (User m))
  | ask (u : User m) (ctr : Nat) (us : List (User m))

abbrev St (P : Suite) (n m : Nat) := Bool × Work m × List (Response (User m) P n)

def beginWith : Response (User m) P n → Tick Bool
  | .inl (.ready keys) => V.choose keys
  | _ => ⟨false,1⟩

def start (d : Bool) : Work m :=
  if d then .queue C.steps [] else .queue (Wave.setup 0 (guests m)) (List.finRange (m+1))

def action (d : Bool) (hs : List (Response (User m) P n)) : Work m → Tick (Bool ⊕ Request (User m))
  | .queue [] [] =>
    let guess := V.vote d hs
    ⟨.inl guess.value,guess.steps + 4⟩
  | .queue (r :: _) _ => ⟨.inr r,4⟩
  | .queue [] (u :: _) => ⟨.inr (.update u),4⟩
  | .ask u ctr _ => ⟨.inr (.challenge u ctr),4⟩

def advance (answer : Response (User m) P n) : Work m → Work m
  | .queue (_ :: rs) us => .queue rs us
  | .queue [] (u :: us) =>
    match answer with
    | .inl (.published ctr _) => .ask u ctr us
    | _ => .queue [] []
  | .queue [] [] => .queue [] []
  | .ask _ _ us => .queue [] us

def machine : Actor.Code P m n (St P n m) where
  boot y :=
    let a := beginWith V y
    ⟨(a.value,start C a.value,[y]),a.steps + 8⟩
  move s := action V s.1 s.2.2 s.2.1
  resume s y := ⟨(s.1,advance y s.2.1,y :: s.2.2),8⟩

def model (d : Bool) (hs : List (Response (User m) P n)) :
    Work m → Strategy (User m) (Response (User m) P n)
  | .queue rs us => perform (Round.requests (judge V d) us) rs hs
  | .ask u ctr us => .ask (.challenge u ctr) fun y ↦ Round.requests (judge V d) us (hs ++ [y])

theorem view (d : Bool) (hs : List (Response (User m) P n)) (s : Work m) :
    model V d hs s =
      match (action V d hs.reverse s).value with
      | .inl b => .stop b
      | .inr r => .ask r fun y ↦ model V d (hs ++ [y]) (advance y s) := by
  match s with
  | .ask .. => rfl
  | .queue (_ :: _) _ => rfl
  | .queue [] [] => rfl
  | .queue [] (u :: us) =>
    rw [model,perform,Round.requests,action]
    refine congrArg (Strategy.ask _) (funext fun y ↦ ?_)
    rcases y with answer|key
    · cases answer <;> first | rfl | simp only [advance,model,List.append_assoc,List.singleton_append]
    · rfl

theorem compile (d : Bool) (hs : List (Response (User m) P n)) (s : Work m)
    (fit : (model V d hs s).Within q) :
    (machine C V).compile q (d,s,hs.reverse) = model V d hs s := by
  induction q generalizing s hs with
  | zero =>
    rw [view] at fit ⊢
    rw [Actor.compile]
    simp only [machine]
    cases move : (action V d hs.reverse s).value with
    | inl => rfl
    | inr => rw [move] at fit; exact False.elim fit
  | succ q ih =>
    rw [view] at fit ⊢
    simp only [Actor.compile,machine]
    cases move : (action V d hs.reverse s).value with
    | inl => rfl
    | inr r =>
      rw [move] at fit
      refine congrArg (Strategy.ask r) (funext fun y ↦ ?_)
      simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append] using!
        ih (hs ++ [y]) (advance y s) (fit y)

theorem planned (y : Response (User m) P n) :
    model V (beginWith V y).value [y] (start C (beginWith V y).value) =
      strategy C (route V) (judge V) y := by
  have go (d : Bool) : model V d [y] (start C d) = branch C d (judge V d) y := by
    cases d <;> rfl
  rw [go]
  rcases y with a|r
  · cases a <;> rfl
  · rfl

theorem player (room : budget C + 1 ≤ q) :
    (machine C V).player q = strategy C (route V) (judge V) := by
  funext y
  have fit := ((bound C (route V) (judge V)).mono room) y
  rw [← planned] at fit ⊢
  exact compile C V _ [y] _ fit

end Meter

end Example

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase

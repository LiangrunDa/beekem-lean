module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorActor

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

variable (C : BatchCase m) (V : Decisions P n m) {fee : Nat}

structure Within (q fee : Nat) : Prop where
  first : ∀ x, (V.choose x).steps ≤ fee
  last : ∀ d hs, hs.length ≤ q+2 → (V.vote d hs).steps ≤ fee

structure Instructions (m : Nat) where
  closed : List (Request (User m))
  admit : List (Request (User m))
  updates : List (User m)

def tables : Instructions m := ⟨C.steps,Wave.setup 0 (guests m),List.finRange (m+1)⟩

def Instructions.size (L : Instructions m) :=
  L.closed.length + L.admit.length + L.updates.length

theorem size (budgeted : budget C ≤ q) : (tables C).size ≤ 2*q+1 := by
  have first := C.length
  have a : C.capacity ≤ q := (le_max_left _ _).trans budgeted
  have b : freshBudget m ≤ q := (le_max_right _ _).trans budgeted
  unfold freshBudget setupCost at b
  simp only [Instructions.size,tables,Wave.setup_length,Wave.size,List.length_finRange]
  omega

def Instructions.load (L : Instructions m) (d : Bool) : Work m :=
  if d then .queue L.closed [] else .queue L.admit L.updates

theorem loaded (d : Bool) : (tables C).load d = start C d := rfl

theorem retained {d : Nat} {s : St P n m} (seen : (machine C V).Reached d s) :
    s.2.2.length = d+1 := by
  induction seen with
  | start => rfl
  | after _ _ _ ih =>
    exact Nat.succ_eq_add_one _ |>.trans (congrArg Nat.succ ih)

def price (fee : Nat) := fee+9

theorem fast (h : Within V q fee) : (machine C V).Within (q+1) (price fee) := by
  constructor
  · intro answer
    have cost : (beginWith V answer).steps ≤ fee+1 := by
      rcases answer with y|z
      · cases y with
        | ready keys => exact (h.first keys).trans (Nat.le_succ _)
        | _ => exact Nat.succ_le_succ (Nat.zero_le _)
      · exact Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.add_le_add_right cost 8
  · rintro d ⟨mode,plan,hs⟩ seen le
    have length : hs.length ≤ q+2 := (retained C V seen).le.trans (Nat.succ_le_succ le)
    change (action V mode hs plan).steps ≤ _
    match plan with
    | .queue [] [] =>
      exact (Nat.add_le_add_right (h.last mode hs length) 4).trans (Nat.add_le_add_left (by decide) fee)
    | .queue (_ :: _) _ | .queue [] (_ :: _) | .ask .. => exact show 4 ≤ fee+9 by omega
  · exact fun _ _ _ _ _ _ _ ↦ show 8 ≤ fee+9 by omega

def one (gate : P.PK → Tick Bool) (axis : Fin n) (fallback : Bool) : Decisions P n m where
  choose keys := let out := gate (keys 0); ⟨out.value,out.steps+2⟩
  vote _ hs := match hs with
    | .inr (some y) :: _ => ⟨y axis,5⟩
    | _ => ⟨fallback,4⟩

theorem one_fast (gate : P.PK → Tick Bool) (axis : Fin n) (fallback : Bool)
    (cost : ∀ p, (gate p).steps ≤ fee) :
    Within (one (m := m) gate axis fallback) q (fee+5) := by
  constructor
  · intro x
    exact Nat.add_le_add (cost _) (by decide)
  · intro d hs _
    simp only [one]
    split <;> simp only <;> omega

def yes (gate : P.PK → Tick Bool) : Decisions P n m where
  choose keys := let out := gate (keys 0); ⟨out.value,out.steps+2⟩
  vote _ _ := ⟨true,1⟩

theorem yes_fast (gate : P.PK → Tick Bool) (cost : ∀ p, (gate p).steps ≤ fee) :
    Within (yes (n := n) (m := m) gate) q (fee+2) :=
  ⟨fun _ ↦ Nat.add_le_add_right (cost _) 2,
    fun _ _ _ ↦ show 1 ≤ fee+2 by omega⟩

end Meter

end Example

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase

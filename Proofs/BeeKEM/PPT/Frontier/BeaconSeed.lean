module

public import Proofs.BeeKEM.PPT.Frontier.BeaconBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Beacon

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Phase.Private (count)
open Porch (codeMask breadth)
open Classical

def seed (S : Setup P bits) (m q : Nat → Nat) (z : Nat) : Draws S m q z :=
  rank (Training.width S m q z) (fun _ ↦ false)

theorem seed_word (S : Setup P bits) (m q : Nat → Nat) (z : Nat) :
    List.ofFn ((rank _).symm (seed S m q z)) =
      List.replicate (Training.width S m q z) false := by
  rw [seed,Equiv.symm_apply_apply,List.ofFn_const]

noncomputable def mask (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z))
    (ids : Wide.Slot (q z) → (P z).PK) (pk : User (m z) → (P z).PK)
    (sk : User (m z) → (P z).SK) : User (m z) → Bool :=
  if Function.Injective pk then
    free (Pilot.trace S T z k a i false (Pilot.implant ids pk sk (side S m q z (seed S m q z))))
  else fun _ ↦ false

noncomputable def survey (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) :
    Porch.Survey P m q r (breadth m) :=
  fun z k a i ids pk sk ↦ codeMask (mask S T z k a i ids pk sk)

end Beacon

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

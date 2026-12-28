module

public import Proofs.BeeKEM.PPT.Frontier.PilotStable
public import Proofs.BeeKEM.PPT.Frontier.PilotCode
public import Proofs.BeeKEM.PPT.Frontier.PilotUnique
public import Proofs.BeeKEM.PPT.Frontier.PilotSwap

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

namespace Pilot

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

def trace (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (bit : Bool)
    (w : Plain.Tapes P bits m q (Varying.height q) z) : Transcript (User (m z)) :=
  (Levels.firstTree (Training.blank (m z) (q z)) (pos z) (flavor S true z)
    (S.fill z) k (flexPlayer T a.val z) (S.pad z) w.1.1.1).eval
    (ReadTree.cut (FlexEnd.At.cut i bit) (Position.extend w.1.1.2 (S.pad z)))

noncomputable def predict (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (bit : Bool)
    (w : Plain.Tapes P bits m q (Varying.height q) z) : Option (Mask (m z) (q z)) := by
  classical
  exact if Function.Injective (Wide.table w.1.1.1) then
    some (Training.allowed (q z) k (trace S T z k a i bit w)) else none

abbrev Point := Card × Bool × Word × Word × Word × Word
def pointEnc := encProd cardEncoding (encProd encBool (encProd encBits
  (encProd encBits (encProd encBits encBits))))

structure Runs (S : Setup P bits) (W : Wire P) (T : Phase.Private.Tagged P bits m q σ r) where
  run : Point → Bool × Word
  time : ComputableInPolyTime run pointEnc (encProd encBool encBits)
  value : ∀ (t : Seat m q r) (bit : Bool) (j : Draws S m q t.z)
      (ids : Wide.Slot (q t.z) → (P t.z).PK) (pk : User (m t.z) → (P t.z).PK)
      (sk : User (m t.z) → (P t.z).SK),
    let w := implant ids pk sk (side S m q t.z j)
    let y := run (card t,bit,List.ofFn ((rank _).symm j),publicCode W t.z ids,
      publicCode W t.z pk,arr fun u ↦ message S t.z (sk u))
    (y.1 = true ↔ Function.Injective (Wide.table w.1.1.1)) ∧
      y.2 = reportCode (q t.z) (trace S T t.z t.k t.a t.i bit w)

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

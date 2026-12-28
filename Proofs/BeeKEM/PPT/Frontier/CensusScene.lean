module

public import Proofs.BeeKEM.PPT.Frontier.CensusBase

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

namespace Census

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
open Classical

open Notice (transform)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Residual (magnitude Amount)
open Lottery.Retry (mean mean_diff)
open Training (flexActors actual)
open scoped ENNReal

def sample (S : Setup P bits) (m q : Nat → Nat) (z : Nat) (j : Draws S m q z) :=
  Levels.adjust (Training.blank (m z) (q z)) (side S m q z j).1.1.1

def scene (S : Setup P bits) (m q : Nat → Nat) (z k : Nat) (i : Wide.Slot (q z))
    (j : Draws S m q z) : Board (User (m z)) (P z) (bits z) :=
  let D := generate (m z) (q z) _ (Varying.positive q z) (S.K z) (S.e z)
  let x := sample S m q z j
  ⟨D.publicInputs x,fun v ↦ transform S m q z x v.op (D.rootOutput x v),
    fun b ↦ ReadTree.cut (FlexEnd.At.cut i b) (Position.extend (side S m q z j).1.1.2 (S.pad z)),k⟩

def starts (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z : Nat) (j : Draws S m q z) : Voters (User (m z)) (P z) (bits z) (count r z) :=
  let x := sample S m q z j
  fun a ↦ flexPlayer T a.val z (Derived.tags x) (.inl (.ready (Intake.initial x)))

theorem scene_play (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (i : Wide.Slot (q z)) (j : Draws S m q z) (a : Fin (count r z)) (b : Bool) :
    (scene S m q z k i j).play b (starts S T z j a) =
      Training.actual S true (flexActors (fun _ ↦ T)) z k a i b j := by
  unfold Training.actual Training.observed Screen.view Data.derivedView Public.Inputs.tree
  rw [Before.eval]
  rfl

abbrev Gate (m q : Nat → Nat) :=
  ∀ z, Nat → Wide.Slot (q z) → Transcript (User (m z)) → Prop

def due (C : Gate m q) (z k : Nat) (i : Wide.Slot (q z))
    (t : Transcript (User (m z))) : Prop :=
  Screen.Accept k i.val t ∧ ¬ C z k i t

def cheap (m q : Nat → Nat) (d : Nat) : Gate m q :=
  fun z k i t ↦ Cuts.Full (Varying.positive q z) k i t ∧
    Beacon.price (Varying.positive q z) k i t ≤ d

def level (m q : Nat → Nat) : Gate m q :=
  fun z k i t ↦ Cuts.Full (Varying.positive q z) k i t

def ignore (r : Nat → Nat) (C : Gate m q) : Records.Criteria m q r :=
  fun z k _ i ↦ C z k i

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

module

public import Proofs.BeeKEM.PPT.Frontier.PolarBase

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

namespace Polar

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

abbrev Flags (r : Nat → Nat) := ∀ z, Fin (count r z) → Finset Nat

def Fast (r : Nat → Nat) (I : Flags r) : Prop :=
  ∃ f : (Nat × Word) × Nat → Bool,
    ComputableInPolyTime f (encProd (encProd encUnary encBits) encUnary) encBool ∧
    ∀ z (a : Fin (count r z)) i, f ((z,toss a),i) = true ↔ i ∈ I z a

def plan (m r : Nat → Nat) (I : Flags r) : ScreenLog.Plan m r :=
  fun z k a ↦ mask (User (m z)) k (I z a)

def ghost (S : Setup P bits) (I : Flags r) (T : Phase.Private.Tagged P bits m q σ r) :
    Phase.Private.Tagged P bits m q (fun z ↦ Nat × σ z) r :=
  fun z a ↦
    let c := T z a
    ⟨fun ids ↦
      let d := c.value ids
      let u := d.value
      ⟨{ boot := fun y ↦ ⟨(0,(u.boot y).value),(u.boot y).steps + 1⟩
         move := fun x ↦ u.move x.2
         resume := fun x y ↦
           let t := if x.1 ∈ I z a then y else
             match (u.move x.2).value with
             | .inl _ => y
             | .inr v => Copies.reply (fun _ : Neighborhood.Coord (m z) (q z) ↦ S.fill z) v y
           ⟨(x.1 + 1,(u.resume x.2 t).value),(u.move x.2).steps + (u.resume x.2 t).steps + 1⟩ },d.steps⟩,
      c.steps⟩

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

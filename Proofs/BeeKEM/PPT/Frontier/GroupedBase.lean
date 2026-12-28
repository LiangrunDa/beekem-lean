module

public import Proofs.BeeKEM.PPT.Frontier.OmissionFinal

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

namespace Grouped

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
open Training (flexActors)
open scoped ENNReal

open Census (Board Voters Line scene starts)
open Finset
open Polar (delta)

open Polar (Flags Fast)
open Levels.Family (cut)
open Moving (available)

open Influence (weight finish pool cost)
open Phase.Learning (mean_switch mean_sum)

abbrev Index := Nat → Nat → Nat

def Efficient (c : Index) :=
  ComputableInPolyTime (fun v : Nat × Nat ↦ c v.1 v.2) (encProd encUnary encUnary) encUnary

def mask {M : Nat} (c : Index) (k : Nat) (I : Finset Nat) : Veil.Plan (User M) :=
  fun d x ↦ ⟨if c d x.val ∈ I then k else 0, 0⟩

def plan (m r : Nat → Nat) (c : Index) (I : Flags r) : ScreenLog.Plan m r :=
  fun z k a ↦ mask (M := m z) c k (I z a)

def tag {M : Nat} (c : Index) (d : Nat) : Request (User M) → Nat
  | .compromise x => c d x.val
  | _ => c d 0

def ghost (S : Setup P bits) (c : Index) (I : Flags r) (T : Phase.Private.Tagged P bits m q σ r) :
    Phase.Private.Tagged P bits m q (fun z ↦ Nat × σ z) r :=
  fun z a ↦
    let b := T z a
    ⟨fun ids ↦
      let v := b.value ids
      let u := v.value
      ⟨{ boot := fun y ↦ ⟨(0,(u.boot y).value),(u.boot y).steps + 1⟩
         move := fun x ↦ u.move x.2
         resume := fun x y ↦
           let t := match (u.move x.2).value with
             | .inl _ => y
             | .inr w => if tag c x.1 w ∈ I z a then y else
                 Copies.reply (fun _ : Neighborhood.Coord (m z) (q z) ↦ S.fill z) w y
           ⟨(x.1 + 1,(u.resume x.2 t).value),(u.move x.2).steps + (u.resume x.2 t).steps + 1⟩ },v.steps⟩,
      b.steps⟩

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

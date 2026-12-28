module

public import Scratch.BeeKEMPPT.LendBooks
public import Scratch.BeeKEMPPT.LendDispatchBase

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

namespace Lend

open Copies (Bank bank)
open Adaptive (Policy Listing Jobs)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Layers (address decode decode_value splitRow rows rowCount direction FlexSheet FlexSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)
open Residual (magnitude Amount)
open Lottery.Retry (mean)
open Levels.Family (cut scale_small)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h r L : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => Moving.size L H

variable (G : Books m q L) (S : Setup P bits)
    (U : Nat → Phase.Private.Tagged P bits m q σ (width bits m q r))

abbrev entries (G : Books m q L) (r : Nat → Nat) (z k : Nat) :=
  Moving.batch (plans G r) H z k

def layer (G : Books m q L) (z k : Nat) (i : Wide.Slot (q z)) (l : Fin (N z)) :=
  G.cover z k i (finProdFinEquiv.symm l : Fin (L z) × Fin (H z + 1)).1

def machine (z k : Nat) (a : Fin (Phase.Private.count r z))
    (u : Bank (P z) (m z) (q z)) :=
  fix (U (clipped q z k)) (joint S m q r z a u).val z

def users (z k : Nat) (a : Fin (Phase.Private.count r z)) : Family (P z) (bits z) (m z) (q z) :=
  fun u ↦ select (machine S U z k a u)

def trial (z k : Nat) (x : Fin (rowCount q N r z)) (j : Wide.Slot (q z)) (b : Bool) :=
  let (a,i,l) := (splitRow x : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (N z))
  let J := entries G r z k a i
  dispatch (layer G z k i l) (J.policy l) (J.depth l) (J.test l) (pos z) (S.fill z) k
    (S.pad z) i j (direction i j b) (users S U z k a) (S.enc z)

def tests : FlexSheets P bits m q H (rowCount q N r) := fun z k ↦
  { site := Moving.site (entries G r z k)
    cell := trial G S U z k
    device := fun x b ↦
      let v := (finProdFinEquiv.symm x : Fin (rowCount q N r z) × Wide.Slot (q z))
      let y := (splitRow v.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (N z))
      let a := y.1
      let i := y.2.1
      let l := y.2.2
      let j := v.2
      let J := entries G r z k a i
      { run := fun ps w pk vs out ↦
          let cache := Cost.Path.table fun d ↦ (⟨S.enc z (out d),4⟩ : Cost.Tick _)
          let u := funds (layer G z k i l) (pos z) (S.fill z) w.1.1.1
          let run := Adaptive.Eval.compute (J.depth l) (Moving.routine J l)
            (pos z) (derived (S.enc z)) (S.fill z) k (machine S U z k a u) (S.pad z)
            i j (direction i j b) ps w pk vs cache.value
          ⟨run.value, run.steps + cache.steps + 8⟩
        correct := by
          intro ps w pk vs out
          simp only [Cost.Path.table_value,Adaptive.Eval.compute_value]
          rfl } }

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

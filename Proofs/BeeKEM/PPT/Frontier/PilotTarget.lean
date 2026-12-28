module

public import Proofs.BeeKEM.PPT.Frontier.PilotSafe
public import Proofs.BeeKEM.PPT.Frontier.PilotExchange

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

open Sampler.Bucket (half)
open Training (label draw)
open Lottery.Retry (mean)
open Phase.Private (count)

open Adaptive (Listing axisRate)
open Notice (transform)
open Family (cut)
open RandomBits (clipped clipped_pos clipped_le)
open Records.Digits (full)
open Residual (Amount magnitude)
open scoped ENNReal

open Classical

def PackedAt (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (z k : Nat)
    (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool) (l : Nat) : Prop :=
  let w := side S m q z
  ∀ c : Draws S m q z, ∀ V : Finset (Draws S m q z),
    (∀ x ∈ V, Good S T z k a i b (combine (w c) (w x))) →
    (∀ x ∈ V, ∀ y ∈ V, x ≠ y →
      ¬ Match S T z k a i b (combine (w c) (w x)) (combine (w c) (w y))) →
    V.card ≤ l

def Packed (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) :=
  ∃ e : Nat, ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z + 2 → ∀ a i b,
    PackedAt S T z k a i b ((z+1)^e)

def Found (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (N : Nat → Nat)
    (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool)
    (v : Blocks S m q N z) (w : Table P bits m q z) :=
  Good S T z k a i b w ∧ ∃ j : Fin (N z),
    Match S T z k a i b w (combine w (side S m q z (finFunctionFinEquiv.symm v j)))

noncomputable def earned (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) : Amount :=
  fun z k ↦ mean fun a : Fin (count r z) ↦ ∑ i : Wide.Slot (q z), mean fun v : Blocks S m q N z ↦
    diff fun b ↦ mean fun j : Draws S m q z ↦
      if Found S T N z k a i b v (side S m q z j) then (1 : ℝ) else 0

noncomputable def total (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) : Amount :=
  fun z k ↦ mean fun a : Fin (count r z) ↦ ∑ i : Wide.Slot (q z),
    diff fun b ↦ mean fun j : Draws S m q z ↦
      if Good S T z k a i b (side S m q z j) then (1 : ℝ) else 0

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

module

public import Scratch.BeeKEMPPT.LendTape
public import Scratch.BeeKEMPPT.LendBank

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

structure Books (m q L : Nat → Nat) where
  chart : ∀ z, Nat → Wide.Slot (q z) → Listing (m z) (q z) (L z)
  cover : ∀ z, Nat → Wide.Slot (q z) → Fin (L z) → Mask (m z) (q z)

variable {G : Books m q L}

def plans (G : Books m q L) (r : Nat → Nat) : Moving.Plans m q L r :=
  fun z k _ i ↦ G.chart z k i

structure Printed (G : Books m q L) where
  book : ∀ r, Moving.Printed (plans G r)
  extra : Moving.Label → Word × Word
  fast : ComputableInPolyTime extra Moving.labelEnc (encProd encBits encBits)
  exact : ∀ {r} (t : Seat m q r) (l : Fin (L t.z)),
    extra (card t,l.val) = maskBits (G.cover t.z t.k t.i l)

def Valid (G : Books m q L) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ i,
    (G.chart z k i).Positive ∧ ∀ l y,
      Neighborhood.Sub (((G.chart z k i).policy l).mask y) (G.cover z k i l)

def longer (p : Inputs S W m q r) : Inputs S W m q (width bits m q r) :=
  ⟨{p.size with privateBits := width_time p},p.program,p.good,p.coin⟩

def extend (t : Seat m q r) (S : Setup P bits) (u : Bank (P t.z) (m t.z) (q t.z)) :
    Seat m q (width bits m q r) :=
  ⟨t.z,t.k,joint S m q r t.z t.a u,t.i,t.j,t.b⟩

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

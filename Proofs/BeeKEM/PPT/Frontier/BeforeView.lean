module

public import Proofs.BeeKEM.PPT.Frontier.BeforeSync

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

namespace Before

section
variable {U : Type} {P : Suite} {n : Nat}

theorem coupled [DecidableEq U] {Ω : Type} (D : Data U Ω P n) (f : Transform Ω n)
    (k : Nat) (A : Game.Player U (Controller.Reply n (Live.Reply U P)))
    {x y : Ω} (hi : D.initial x = D.initial y) (hc : D.keys x = D.keys y)
    (p p' : ReadTree.Policy (Bits n)) :
    early (Screen.view D f k A x p) = early (Screen.view D f k A y p') := by
  unfold Screen.view Data.derivedView Public.Inputs.tree
  rw [eval,eval]
  have hs : (D.publicInputs x).initial = (D.publicInputs y).initial := hi
  have he : (D.publicInputs x).compromise = (D.publicInputs y).compromise := by
    simp only [Data.publicInputs,hc]
  rw [hs]
  exact sync hs he _ _ _ _ k _ _ _ trivial

end

section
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

theorem fixed (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool)
    (x y : Pilot.Table P bits m q z) :
    early (Pilot.view S T z k a i b (Pilot.combine x y)) =
      early (Pilot.view S T z k a i b x) := by
  unfold Pilot.view Training.observed
  dsimp only
  apply coupled <;> rfl

end

end Before

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

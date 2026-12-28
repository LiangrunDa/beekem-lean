module

public import Proofs.BeeKEM.PPT.Frontier.BeforeView
public import Proofs.BeeKEM.PPT.Frontier.BeforeReveal
public import Proofs.BeeKEM.PPT.Frontier.BeforeCount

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

theorem actual (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool)
    (v : Pilot.Table P bits m q z) :
    ∃ x y, Pilot.view S T z k a i b v = Groups.transcript (pos z) (S.K z) (S.e z)
      (transform S m q z) k (flexPlayer T a.val z) x y := by
  let x := Levels.adjust (Training.blank (m z) (q z)) v.1.1.1
  let p := ReadTree.cut (FlexEnd.At.cut i b) (Position.extend v.1.1.2 (S.pad z))
  obtain ⟨y,view,_⟩ := Screen.simulate (fun _ ↦ true) (generate _ _ _ (pos z) (S.K z) (S.e z))
    (transform S m q z) k (flexPlayer T a.val z (Derived.tags x)) x p
  exact ⟨x,y,view⟩

theorem real (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool)
    (v : Pilot.Table P bits m q z) :
    Replay.RealLog (q z) (pos z) k (Pilot.view S T z k a i b v) :=
  Training.observed_real (Select.Meter.Actor.tagged_limit (Phase.Private.fix T a.val) z)
    (Family.space q z)

theorem on_view {C : Records.Criteria m q r} (ok : After.OnAccept S T C) :
    ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 →
      ∀ a (i : Wide.Slot (q z)) b v, Screen.Accept k i.val (Pilot.view S T z k a i b v) →
        C z k a i (Pilot.view S T z k a i b v) := by
  filter_upwards [ok] with z hz
  intro k lo hi a i b v hit
  have run := real S T z k a i b v
  obtain ⟨x,y,eq⟩ := actual S T z k a i b v
  rw [eq] at run hit ⊢
  exact hz k lo hi a i x y run hit

end Before

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

module

public import Proofs.BeeKEM.PPT.Frontier.RangesPrint

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Levels Levels.Online
open Levels.Online.Adaptive (Policy Listing)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

namespace Ranges

variable {M Q d : Nat}

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

open Phase.Private (count flexPlayer totalFlex)
open Moving (available)
open After (OnAccept missed)
open Records.Digits (full)
open Layers (Seat card cardEncoding)

def few (m q r : Nat → Nat) (d : Nat) : Records.Criteria m q r :=
  fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t →
    (RunBook.counters t).card ≤ d ∨ (LeafChoice.exposed t).card + i.val/(k+1) ≤ d

theorem enough (ok : OnAccept S T (few m q r d)) :
    OnAccept S T (fun z k a i t ↦ cheap m q r d z k a i t ↔ full m q r z k a i t) := by
  apply ok.mono
  intro z k _ _ a i t run hit test
  exact ⟨fun yes ↦ yes.1,fun high ↦ ⟨high,affordable run hit high (test high)⟩⟩

def peers (m q r : Nat → Nat) (d : Nat) : Records.Criteria m q r :=
  fun _ k _ i t ↦ TracePlan.LocalPeers i t ∧ TracePlan.InitialClear k i t ∧
    (LeafChoice.exposed t).card ≤ d

theorem local_cover (ok : OnAccept S T (peers m q r d)) : OnAccept S T (cheap m q r d) := by
  apply ok.mono
  intro z k lo _ a i t run hit test
  exact ⟨(run.local_full hit test.1).mpr test.2.1,
    (RunBook.price_exposed run hit lo test.1).le.trans test.2.2⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem close (d : Nat) (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) :
    Residual.Close (totalFlex (Varying.positive q) S T) (missed S T (cheap m q r d)) := by
  refine Records.combine (client.moving_close b hk se (printer p d))
    (After.replace p hk (Filter.Eventually.of_forall ?_))
  intro z k _ _ a i x y t run hit
  exact price_iff m q r d z k a i t run hit

end Ranges

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

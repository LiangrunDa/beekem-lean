module

public import Proofs.BeeKEM.PPT.Frontier.BeaconLift
public import Proofs.BeeKEM.PPT.Frontier.BeaconBudget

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

namespace Beacon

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
open Porch (codeMask breadth)
open Classical

open After (OnAccept missed)
open Records.Digits (full)
variable {d₀ : Nat}

def cheap (m q r : Nat → Nat) (d : Nat) : Records.Criteria m q r :=
  fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t ∧ price (Varying.positive q z) k i t ≤ d

theorem price_iff (m q r : Nat → Nat) (d z k : Nat) (a : Fin (count r z))
    (i : Wide.Slot (q z)) (t : Transcript (User (m z))) (lo : 1 ≤ k)
    (run : Replay.RealLog (q z) (Varying.positive q z) k t) (hit : Screen.Accept k i.val t) :
    reached (Ranges.plans m q r d) z k a i t ↔ cheap m q r d z k a i t := by
  rw [cheap,← exact_price d lo run hit]
  constructor
  · rintro ⟨j,ok⟩
    exact ⟨Ranges.book (m z) (q z) d j.val,ok⟩
  rintro ⟨v,ok⟩
  obtain ⟨j,rfl⟩ := Ranges.onto v
  exact ⟨j,ok⟩

def few (m q r : Nat → Nat) (d : Nat) : Records.Criteria m q r :=
  fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t →
    (counters t).card ≤ d ∨ (users (q z) k t).card +
      min (TracePlan.extra (Varying.positive q z) i t).toRight.card ((RunBook.history (users (q z) k t) i t).card /
        (k+1)) ≤ d

theorem enough (ok : OnAccept S T (few m q r d₀)) :
    OnAccept S T (fun z k a i t ↦ cheap m q r d₀ z k a i t ↔ full m q r z k a i t) := by
  apply ok.mono
  intro z k _ _ a i t run hit test
  refine ⟨fun yes ↦ yes.1,fun high ↦ ⟨high,?_⟩⟩
  rcases test high with few|localFee
  · exact (price_counters high run).trans few
  rw [← min_add_add_left] at localFee
  exact (le_min (price_extra run hit) (price_history run hit high)).trans localFee

def peers (m q r : Nat → Nat) (d : Nat) : Records.Criteria m q r :=
  fun z k _ i t ↦ TracePlan.LocalPeers i t ∧ TracePlan.InitialClear k i t ∧
    (users (q z) k t).card ≤ d

theorem local_cover (ok : OnAccept S T (peers m q r d₀)) : OnAccept S T (cheap m q r d₀) := by
  apply ok.mono
  intro z k _ _ a i t run hit test
  exact ⟨(run.local_full hit test.1).mpr test.2.1,(price_local run hit test.1).le.trans test.2.2⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem interval (d : Nat) (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) :
    Residual.Close (totalFlex pos S T) (missed S T (cheap m q r d)) := by
  refine Records.combine (close b hk se client (Ranges.printer p d))
    (After.replace p hk (Filter.Eventually.of_forall ?_))
  intro z k lo _ a i x y t run hit
  exact price_iff m q r d z k a i t lo run hit

end Beacon

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

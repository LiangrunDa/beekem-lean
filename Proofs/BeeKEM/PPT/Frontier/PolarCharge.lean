module

public import Proofs.BeeKEM.PPT.Frontier.PolarVisible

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

open Notice (transform)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Residual (magnitude Amount)
open Lottery.Retry (mean mean_diff)
open Training (flexActors)
open scoped ENNReal

variable {I J : Flags r}

def high (m q : Nat → Nat) (z k : Nat) (I : Finset Nat) (i : Wide.Slot (q z))
    (t : Transcript (User (m z))) : Prop :=
  Cuts.Full (Varying.positive q z) k i (ScreenLog.masked (mask _ k I) t)

noncomputable def ballot (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z))
    (E : Wide.Slot (q z) → Transcript (User (m z)) → Prop) (B : Finset Nat) : ℝ :=
  ∑ i, diff fun b ↦ mean fun j : Draws S m q z ↦
    let u := trace S T z k a i b j B
    if Screen.Accept k i.val u ∧ E i u then (1 : ℝ) else 0

noncomputable def value (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (I J : Flags r) : Amount :=
  fun z k ↦ mean fun a ↦ ballot S T z k a (high m q z k (I z a)) (J z a)

open Moving (available)

theorem charge (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (I J : Flags r)
    (d z k : Nat) (lo : 1 ≤ k) (hi : k ≤ q z+2)
    (a : Fin (count r z)) (sub : J z a ⊆ I z a) (size : (I z a).card ≤ d)
    (i : Wide.Slot (q z)) (b : Bool) (j : Draws S m q z) :
    let t := Training.actual S true (flexActors (sent S T I J)) z k a i b j
    let u := trace S T z k a i b j (J z a)
    (Screen.Accept k i.val t ∧ available (Ranges.plans m q r d) z k a i t) ↔
      (Screen.Accept k i.val u ∧ high m q z k (I z a) i u) := by
  intro t u
  have eq := visible S T I J z k lo hi a sub i b j
  have run : Replay.RealLog (q z) (pos z) k t :=
    Training.real_log (Training.flex_bounded (sent S T I J))
  rw [← eq.screen i.val]
  apply and_congr_right
  intro hit
  have log : t = ScreenLog.masked (mask _ k (I z a)) u := eq.exact_on hit.1
  have few : (RunBook.counters t).card ≤ d := by
    rw [log]
    exact (projected_counters _ _ _).trans size
  have paid := Ranges.price_iff m q r d z k a i t run hit
  rw [paid, Ranges.cheap, high, ← log]
  exact and_iff_left_of_imp fun full ↦ (RunBook.price_counters full run).trans few

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

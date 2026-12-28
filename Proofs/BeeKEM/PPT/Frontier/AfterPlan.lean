module

public import Proofs.BeeKEM.PPT.Frontier.AfterEstimate
public import Proofs.BeeKEM.PPT.Frontier.AfterGate
public import Proofs.BeeKEM.PPT.Frontier.AfterPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace After

open Levels
open Porch (breadth Visited codeMask)

open Phase.Private.Window
open Moving (size)

variable {P : Nat → Suite} {bits m q r s L d : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Notice (transform)
open Levels.Family (cut)
open RandomBits (clipped clipped_le clipped_pos)
open Phase.Private (flexPlayer totalFlex)
open Lottery.Retry (mean)

open Ranking (parts tableAt plan)
variable {N : Nat → Nat}

theorem explains_plan (m q r N d : Nat → Nat) :
    Explains (gate m q d) (plan m q r N) (samples m q r N d) := by
  intro z k hp _ a i t run hit
  let E := parts (m z) (q z) (N z)
  rw [gate_iff m q _ d z k a i t run hit]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨le,b,c,yes⟩ := (probe_covers (d z) _ hp run hit).mp hj
    refine ⟨le,E.symm (j,b,c),?_⟩
    change Covers (After.restrict (free t) (tableAt m q r N z a i (E.symm (j,b,c)))) _ _ _ _
    unfold tableAt
    rw [show parts (m z) (q z) (N z) (E.symm (j,b,c)) = _ from E.apply_symm_apply _]
    exact yes
  rintro ⟨le,l,good⟩
  refine ⟨(E l).1,(probe_covers (d z) _ hp run hit).mpr ?_⟩
  exact ⟨le,(E l).2.1,(E l).2.2,good⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem priced_close (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T)
    (hd : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    Residual.Close (totalFlex pos S T) (cut q (Records.loss S (transform S m q)
      (fun z a ↦ flexPlayer T a.val z) (priced m q r d))) := by
  let N := Sampler.tries (Ranking.budget d)
  let u := Ranking.printer p (FairRows.tries_time (Ranking.budget_time time))
  have x := client.expand p (Ranking.extra_time p.size time)
  have a := opening_gate (Ranking.boxes b time) hk se x u (gate_time p time)
    (explains_plan m q r N d)
  rw [Extra.flex_total] at a
  refine Records.combine a ?_
  exact After.estimate p hk hd
    (fun z a ↦ flexPlayer (Extra.expand (Ranking.extra m q d) T) a.val z)
    (Extra.flex_play (Ranking.extra m q d) T)

end After

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

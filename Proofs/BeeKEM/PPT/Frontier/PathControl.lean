module

public import Proofs.BeeKEM.PPT.Frontier.PathCatalog
public import Proofs.BeeKEM.PPT.Frontier.PathSmall

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

open Levels.Family.Disclosure.Reads
open Levels.Family.Disclosure.Reads.FrontierBound (cold tail exceptional)
open Oracle.RandomBits (clipped_pos clipped_le)
open Batch.Path (diff)
open Lottery.Retry (mean)
open Ranking (leftOut leftOut_iff fee_pos fee_time)
open Levels.Family.Attention (mass)

open HistoryClient Training Paths

include b hk se

theorem FlexClient.path_close (client : FlexClient (channel S W m) W T)
    (ok : Catalog S true (flexActors (HistoryClient.flex S (zero r) T))) :
    Residual.Close (totalFlex (Varying.positive q) S T) (flexSteps S T) := by
  have lim := flex_bounded (HistoryClient.flex S (zero r) T)
  have ctrl := client.history p (fast_zero q r)
  have tiny := Training.finish (bounded p.size.queries) lim (ok.packed lim) ok.filled
    (fun e ↦ ctrl.sample_close b hk se (FairRows.base_time e))
  refine tiny.mono fun z k pos ↦ ?_
  have eq := HistoryClient.flex_value (Varying.positive q) S T z k
    (u := zero r) (a := 0) (fun _ ↦ rfl) pos
  simp only [magnitude,flex_sum,eq,sub_sub_cancel,le_refl]

include out

theorem RawClient.path_close (client : RawClient (channel S W m) q D)
    (ok : Catalog S false (rawActors q (HistoryClient.raw S q (zero r) D))) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (rawSteps S D q) := by
  have lim := raw_bounded q (HistoryClient.raw S q (zero r) D)
  have ctrl := client.history p (fast_zero q r)
  have tiny := Training.finish (bounded p.size.queries) lim (ok.packed lim) ok.filled
    (fun e ↦ ctrl.sample_close b hk se out (FairRows.base_time e))
  refine tiny.mono fun z k pos ↦ ?_
  have eq := HistoryClient.raw_value (Varying.positive q) S D z k (q := q)
    (u := zero r) (a := 0) (fun _ ↦ rfl) pos
  simp only [magnitude,raw_sum,eq,sub_sub_cancel,le_refl]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

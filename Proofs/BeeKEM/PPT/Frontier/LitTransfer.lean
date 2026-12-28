module

public import Proofs.BeeKEM.PPT.Frontier.LitClear
public import Proofs.BeeKEM.PPT.Frontier.LitRisk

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

open FrontierBound (risk)
open VisibleRoute
namespace HistoryClient

variable {U : Nat → Tagged P bits m q σ r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {e : Nat}

include b hk se

theorem flex_transfer (client : FlexControl (channel S W m) W U) (low : 3 ≤ e)
    (few : UniformSmall (mass q (fun z k ↦ Many.flexWeights (Varying.positive q) S (U k) z k)
      (risk m q e)))
    (clear : UniformSmall (mass q (fun z k ↦ Many.flexWeights (Varying.positive q) S (U k) z k)
      (cold m q))) :
    UniformSmall (magnitude (fun z k ↦ totalFlex (Varying.positive q) S (U (clipped q z k)) z k)) := by
  apply (client.risk_close b hk se low few).transfer
  exact clear.mono fun z k _ ↦ Many.flex_le (Varying.positive q) S (U (clipped q z k))
    (cold m q) z (clipped q z k)

include out in
theorem raw_transfer (client : RawControl (channel S W m) q B) (low : 3 ≤ e)
    (few : UniformSmall (mass q (fun z k ↦ Many.rawWeights (Varying.positive q) S (B k) q z k)
      (risk m q e)))
    (clear : UniformSmall (mass q (fun z k ↦ Many.rawWeights (Varying.positive q) S (B k) q z k)
      (cold m q))) :
    UniformSmall (magnitude (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S
      (B (clipped q z k)) z k)) := by
  apply (client.risk_close b hk se out low few).transfer
  exact clear.mono fun z k _ ↦ Many.raw_le (Varying.positive q) S (B (clipped q z k)) q
    (cold m q) z (clipped q z k)

end HistoryClient
end Proofs.BeeKEM.Security.PPT.Frontier.Fields

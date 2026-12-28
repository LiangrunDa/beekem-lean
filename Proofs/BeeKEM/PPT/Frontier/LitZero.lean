module

public import Proofs.BeeKEM.PPT.Frontier.LitTransfer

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

include b hk se

theorem flex_base (client : FlexClient (channel S W m) W T) {e : Nat} (low : 3 ≤ e)
    (few : UniformSmall (mass q (flexLaw S T) (risk m q e))) :
    UniformSmall (magnitude (fun z k ↦ Secret.flexValue (Varying.positive q) S S.fill T
      z (clipped q z k) 0)) := by
  have exec := client.history p (fast_zero q r)
  have tiny := flex_transfer b hk se exec low few (flex_clear S T)
  refine tiny.mono fun z k pos ↦ ?_
  apply le_of_eq
  exact (congrArg (fun v : ℝ ↦ ENNReal.ofReal |v|) (flex_value (Varying.positive q) S T z k (u := zero r)
    (a := 0) (fun _ ↦ rfl) pos)).symm

include out in
theorem raw_base (client : RawClient (channel S W m) q D) {e : Nat} (low : 3 ≤ e)
    (few : UniformSmall (mass q (rawLaw S D q) (risk m q e))) :
    UniformSmall (magnitude (fun z k ↦ Secret.rawValue (Varying.positive q) S S.fill D q
      z (clipped q z k) 0)) := by
  have exec := client.history p (fast_zero q r)
  have tiny := raw_transfer b hk se out exec low few (raw_clear S D q)
  refine tiny.mono fun z k pos ↦ ?_
  apply le_of_eq
  exact (congrArg (fun v : ℝ ↦ ENNReal.ofReal |v|) (raw_value (Varying.positive q) S D z k (q := q) (u := zero r)
    (a := 0) (fun _ ↦ rfl) pos)).symm

end HistoryClient
end Proofs.BeeKEM.Security.PPT.Frontier.Fields

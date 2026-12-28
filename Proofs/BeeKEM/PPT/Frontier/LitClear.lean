module

public import Proofs.BeeKEM.PPT.Frontier.LitValue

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

noncomputable def flexLaw (S : Setup P bits) (T : Tagged P bits m q σ r) :
    Attention.Law m := fun z k ↦ Many.flexWeights (Varying.positive q) S (flex S (zero r) T k) z k

noncomputable def rawLaw (S : Setup P bits) (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat) :
    Attention.Law m := fun z k ↦ Many.rawWeights (Varying.positive q) S (raw S q (zero r) D k) q z k

theorem flex_clear (S : Setup P bits) (T : Tagged P bits m q σ r) :
    UniformSmall (mass q (flexLaw S T) (cold m q)) := by
  apply FrontierBound.empty_mass
  intro z k _ _
  apply Many.flex_zero (flex S (zero r) T k)
  intro t b ω
  apply Wallet.no_cold
  simp only [flex_play,zero,VisibleRoute.Prefix.zero,VisibleRoute.endpoint]
  exact VisibleRoute.visible _

theorem raw_clear (S : Setup P bits) (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat) :
    UniformSmall (mass q (rawLaw S D q) (cold m q)) := by
  apply FrontierBound.empty_mass
  intro z k _ _
  apply Many.raw_zero (raw S q (zero r) D k) q
  intro t b ω
  apply Wallet.no_cold
  simp only [raw_play,zero,VisibleRoute.Prefix.zero,VisibleRoute.endpoint]
  exact VisibleRoute.visible _

end HistoryClient
end Proofs.BeeKEM.Security.PPT.Frontier.Fields

module

public import Proofs.BeeKEM.PPT.Frontier.LitClient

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

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : Tagged P bits m q σ r)
    (D : Phase.Private.Original P bits m σ r) (z k : Nat)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem flex_value {u : Cut r} {a : Nat}
    (ok : ∀ t, u z (clipped q z k) t = a) (pos : 1 ≤ k) :
    totalFlex hh S (flex S u T (clipped q z k)) z k =
      Secret.flexValue hh S S.fill T z (clipped q z k) a := by
  rw [EndClient.flex_clip]
  unfold totalFlex Phase.Randomize.avg Secret.flexValue
  apply congrArg mean
  funext t
  dsimp only
  rw [Residual.flexTotal,flex_play,ok,ScreenLog.current (clipped_pos q z pos) (clipped_le q z k),
    Secret.flex_rate]

theorem raw_value {u : Cut r} {a : Nat}
    (ok : ∀ t, u z (clipped q z k) t = a) (pos : 1 ≤ k) :
    totalRaw m q h hh S (raw S q u D (clipped q z k)) z k =
      Secret.rawValue hh S S.fill D q z (clipped q z k) a := by
  rw [EndClient.raw_clip]
  unfold totalRaw Phase.Randomize.avg Secret.rawValue
  apply congrArg mean
  funext t
  dsimp only
  rw [Residual.rawTotal,raw_play,ok,ScreenLog.current (clipped_pos q z pos) (clipped_le q z k),
    Secret.raw_rate]

end HistoryClient
end Proofs.BeeKEM.Security.PPT.Frontier.Fields

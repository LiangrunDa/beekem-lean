module

public import Proofs.BeeKEM.PPT.Frontier.LitValue
public import Proofs.BeeKEM.PPT.Frontier.LitStable
public import Proofs.BeeKEM.Security.VisibleRouteSecretPivot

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

noncomputable def steps (m q : Nat → Nat) (F : Nat → Nat → Nat → ℝ) : Residual.Amount :=
  fun z k ↦ let a := F z (clipped q z k)
    ∑ j ∈ Finset.range (VisibleRoute.Prefix.length m q z), (a (j+1) - a j)

noncomputable def flexSteps (S : Setup P bits) (T : Tagged P bits m q σ r) :=
  steps m q (Secret.flexValue (Varying.positive q) S S.fill T)

noncomputable def rawSteps (S : Setup P bits) (D : Phase.Private.Original P bits m σ r)
    (q : Nat → Nat) :=
  steps m q (Secret.rawValue (Varying.positive q) S S.fill D q)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem flex_sum (S : Setup P bits) (T : Tagged P bits m q σ r) (z k : Nat) :
    flexSteps S T z k = totalFlex (Varying.positive q) S T z k -
      Secret.flexValue (Varying.positive q) S S.fill T z (clipped q z k) 0 := by
  dsimp only [flexSteps,steps]
  rw [Finset.sum_range_sub,Secret.flex_end,← EndClient.flex_clip]

theorem raw_sum (S : Setup P bits) (D : Phase.Private.Original P bits m σ r)
    (q : Nat → Nat) (z k : Nat) :
    rawSteps S D q z k = totalRaw m q (Varying.height q) (Varying.positive q) S D z k -
      Secret.rawValue (Varying.positive q) S S.fill D q z (clipped q z k) 0 := by
  dsimp only [rawSteps,steps]
  rw [Finset.sum_range_sub,Secret.raw_end,← EndClient.raw_clip]

theorem flex_flat (ok : Secret.FlexStable S.fill T) (z k : Nat) (pos : 1 ≤ k) :
    flexSteps S T z k = 0 := by
  rw [flex_sum,flex_stable _ _ _ ok _ _ _ (clipped_pos q z pos),← EndClient.flex_clip,sub_self]

theorem raw_flat (ok : Secret.RawStable S.fill q D) (z k : Nat) (pos : 1 ≤ k) :
    rawSteps S D q z k = 0 := by
  rw [raw_sum,raw_stable _ _ _ _ ok _ _ _ (clipped_pos q z pos),← EndClient.raw_clip,sub_self]

end HistoryClient
end Proofs.BeeKEM.Security.PPT.Frontier.Fields

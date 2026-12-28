module

public import Proofs.BeeKEM.PPT.Frontier.LitSteps
public import Proofs.BeeKEM.PPT.Frontier.LitZero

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

private theorem combine {x y a c u : Residual.Amount} (near : Residual.Close u c)
    (step : ∀ z k, y z k = x z k - a z k)
    (base : ∀ z k, 1 ≤ k → u z k = a z k) :
    Residual.Close x (fun z k ↦ y z k + c z k) := by
  unfold Residual.Close at *
  refine near.mono fun z k pos ↦ ?_
  simp only [magnitude,step,base z k pos,← sub_sub,sub_sub_cancel,le_refl]

private theorem sums {x y a : Residual.Amount} (tiny : UniformSmall (magnitude a))
    (step : ∀ z k, y z k = x z k - a z k) : Residual.Close x y := by
  refine tiny.mono fun z k _ ↦ ?_
  simp only [magnitude,step,sub_sub_cancel,le_refl]

variable {d : Nat → Nat}

noncomputable def flexRest (S : Setup P bits) (T : Tagged P bits m q σ r) (d : Nat → Nat) :
    Residual.Amount := fun z k ↦
  Many.flexGap (Varying.positive q) S (flex S (zero r) T (clipped q z k))
    (leftOut m q d) z (clipped q z k)

noncomputable def rawRest (S : Setup P bits) (D : Phase.Private.Original P bits m σ r)
    (q d : Nat → Nat) : Residual.Amount := fun z k ↦
  Many.rawGap (Varying.positive q) S (raw S q (zero r) D (clipped q z k)) q
    (leftOut m q d) z (clipped q z k)

include b hk se

theorem flex_pair (client : FlexClient (channel S W m) W T)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (fun z k ↦ flexSteps S T z k + flexRest S T d z k) := by
  have near := (client.history p (fast_zero q r)).tail_close b hk se pos time
  exact combine near (flex_sum S T)
    (fun z k ↦ flex_value (Varying.positive q) S T z k (u := zero r) (a := 0) (fun _ ↦ rfl))

theorem flex_change (client : FlexClient (channel S W m) W T) {e : Nat} (low : 3 ≤ e)
    (few : UniformSmall (mass q (flexLaw S T) (risk m q e))) :
    Residual.Close (totalFlex (Varying.positive q) S T) (flexSteps S T) :=
  sums (flex_base b hk se client low few) (flex_sum S T)

include out

theorem raw_pair (client : RawClient (channel S W m) q D)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (fun z k ↦ rawSteps S D q z k + rawRest S D q d z k) := by
  have near := (client.history p (fast_zero q r)).tail_close b hk se out pos time
  exact combine near (raw_sum S D q)
    (fun z k ↦ raw_value (Varying.positive q) S D z k (q := q) (u := zero r) (a := 0)
      (fun _ ↦ rfl))

theorem raw_change (client : RawClient (channel S W m) q D) {e : Nat} (low : 3 ≤ e)
    (few : UniformSmall (mass q (rawLaw S D q) (risk m q e))) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D) (rawSteps S D q) :=
  sums (raw_base b hk se out client low few) (raw_sum S D q)

end HistoryClient
end Proofs.BeeKEM.Security.PPT.Frontier.Fields

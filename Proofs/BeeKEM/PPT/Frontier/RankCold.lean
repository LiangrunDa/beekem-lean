module

public import Proofs.BeeKEM.PPT.Frontier.RankSplit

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

include b hk se

theorem FlexClient.cold_bound (client : FlexClient (channel S W m) W T) {e : Nat} (low : 3 ≤ e) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k →
      ENNReal.ofReal |totalFlex (Varying.positive q) S T z k -
        Many.flexGap (Varying.positive q) S T (cold m q) z (clipped q z k)| ≤
      ε z + mass q (Many.flexWeights (Varying.positive q) S T) (exceptional m q e) z k := by
  obtain ⟨ε,tiny,close⟩ := client.tail_close b hk se (fee_pos q e) (fee_time p.size e)
  refine ⟨ε,tiny,fun z k pos ↦ ?_⟩
  have step := close z k pos
  simp only [magnitude,Family.cut,Ranking.flex_split S T e z _ (clipped_pos q z pos) (clipped_le q z k),
    ← sub_sub] at step
  exact (Cutoff.plus step).trans (add_le_add le_rfl
    (Many.flex_weight (Varying.positive q) S T (FrontierBound.tail_sub m q low) pos))

theorem FlexClient.cold_close (client : FlexClient (channel S W m) W T) {e : Nat} (low : 3 ≤ e)
    (few : UniformSmall (mass q (Many.flexWeights (Varying.positive q) S T) (exceptional m q e))) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (Family.cut q (Many.flexGap (Varying.positive q) S T (cold m q))) :=
  FrontierBound.distance (client.cold_bound b hk se low) few

include out

theorem RawClient.cold_bound (client : RawClient (channel S W m) q D) {e : Nat} (low : 3 ≤ e) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k →
      ENNReal.ofReal |totalRaw m q (Varying.height q) (Varying.positive q) S D z k -
        Many.rawGap (Varying.positive q) S D q (cold m q) z (clipped q z k)| ≤
      ε z + mass q (Many.rawWeights (Varying.positive q) S D q) (exceptional m q e) z k := by
  obtain ⟨ε,tiny,close⟩ := client.tail_close b hk se out (fee_pos q e) (fee_time p.size e)
  refine ⟨ε,tiny,fun z k pos ↦ ?_⟩
  have step := close z k pos
  simp only [magnitude,Family.cut,Ranking.raw_split S D q e z _ (clipped_pos q z pos) (clipped_le q z k),
    ← sub_sub] at step
  exact (Cutoff.plus step).trans (add_le_add le_rfl
    (Many.raw_weight (Varying.positive q) S D q (FrontierBound.tail_sub m q low) pos))

theorem RawClient.cold_close (client : RawClient (channel S W m) q D) {e : Nat} (low : 3 ≤ e)
    (few : UniformSmall (mass q (Many.rawWeights (Varying.positive q) S D q) (exceptional m q e))) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (Family.cut q (Many.rawGap (Varying.positive q) S D q (cold m q))) :=
  FrontierBound.distance (client.cold_bound b hk se out low) few

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

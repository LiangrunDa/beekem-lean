module

public import Proofs.BeeKEM.PPT.Frontier.RankEdge
public import Proofs.BeeKEM.PPT.Frontier.RankTail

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

namespace Ranking

theorem flex_split (S : Setup P bits) (T : Tagged P bits m q σ r)
    (e z k : Nat) (pos : 1 ≤ k) (cap : k ≤ q z + 2) :
    Many.flexGap (Varying.positive q) S T (leftOut m q (FrontierBound.budget q e)) z k =
      Many.flexGap (Varying.positive q) S T (cold m q) z k +
      Many.flexGap (Varying.positive q) S T (tail m q e) z k := by
  refine Eq.trans ?_ (FrontierBound.flex_split T e pos cap)
  refine congrArg mean (funext fun j ↦ congrArg diff ?_)
  exact Replay.Script.rate (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T j.val z) (S.S z) (Actor.tagged_limit (Phase.Private.fix T j.val) z)
    (Family.space q z) (Varying.positive q z) (leftOut_iff m q _ z k pos cap)

theorem raw_split (S : Setup P bits) (D : Phase.Private.Original P bits m σ r)
    (q : Nat → Nat) (e z k : Nat) (pos : 1 ≤ k) (cap : k ≤ q z + 2) :
    Many.rawGap (Varying.positive q) S D q (leftOut m q (FrontierBound.budget q e)) z k =
      Many.rawGap (Varying.positive q) S D q (cold m q) z k +
      Many.rawGap (Varying.positive q) S D q (tail m q e) z k := by
  refine Eq.trans ?_ (FrontierBound.raw_split D e pos cap)
  refine congrArg mean (funext fun j ↦ congrArg diff ?_)
  exact Replay.Script.rate (S.K z) (S.e z) Data.unchanged
    (fun _ ↦ rawPlayer q D j.val z) (S.S z)
    (fun _ ↦ Actor.originals_limit q (Phase.Private.fix D j.val) z)
    (Family.space q z) (Varying.positive q z) (leftOut_iff m q _ z k pos cap)

end Ranking

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

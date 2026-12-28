module

public import Proofs.BeeKEM.PPT.Frontier.RankBalance
public import Proofs.BeeKEM.PPT.Frontier.RankCollect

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

open Ranking
variable {d : Nat → Nat}

open Levels.Family.Disclosure.Reads.Many (flexGap rawGap)

include b hk se

theorem FlexClient.rank_close (client : FlexClient (channel S W m) W T)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (Family.cut q (Records.loss S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z) (repeatRule r (priced m q d)))) :=
  client.selector_close b hk se (localRule p.size time) pos time

theorem FlexClient.tail_close (client : FlexClient (channel S W m) W T)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (Family.cut q (flexGap (Varying.positive q) S T (leftOut m q d))) := by
  have eq := client.selector_close b hk se (allRule p.size time) pos time
  rw [Ranking.collect (r := r) (q := q) S _ (fun z a ↦ flexPlayer T a.val z) d
    (fun z a ↦ Actor.tagged_limit (Phase.Private.fix T a.val) z)] at eq
  exact eq

include out

theorem RawClient.rank_close (client : RawClient (channel S W m) q D)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (Family.cut q (Records.loss S (fun _ ↦ Data.unchanged)
        (fun z a _ ↦ rawPlayer q D a.val z) (repeatRule r (priced m q d)))) :=
  client.selector_close b hk se out (localRule p.size time) pos time

theorem RawClient.tail_close (client : RawClient (channel S W m) q D)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (Family.cut q (rawGap (Varying.positive q) S D q (leftOut m q d))) := by
  have eq := client.selector_close b hk se out (allRule p.size time) pos time
  rw [Ranking.collect (r := r) (q := q) S _ (fun z a _ ↦ rawPlayer q D a.val z) d
    (fun z a _ ↦ Actor.originals_limit q (Phase.Private.fix D a.val) z)] at eq
  exact eq

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

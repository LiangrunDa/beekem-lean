module

public import Proofs.BeeKEM.PPT.Frontier.RankEstimate
public import Proofs.BeeKEM.PPT.Frontier.RankExtra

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

include b hk se

theorem FlexClient.selector_close (client : FlexClient (channel S W m) W T)
    {R : Ranking.Rule m q} (rule : Selects d R) (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (Family.cut q (Records.loss S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z) (repeatRule r R))) := by
  let N := Sampler.tries (Ranking.budget d)
  let u := printer p (FairRows.tries_time (Ranking.budget_time time))
  have x := client.expand p (extra_time p.size time)
  have a := Moving.flex_gate (Ranking.boxes b time) hk se x.control u
    rule.fast (matches_plan r N rule)
  rw [Moving.flex_total] at a
  change Residual.Close (totalFlex (Varying.positive q) S (Extra.expand (extra m q d) T)) _ at a
  rw [Extra.flex_total] at a
  refine Records.combine a ?_
  exact Ranking.estimate p hk rule pos (fun z a ↦ flexPlayer (Extra.expand (extra m q d) T) a.val z)
    (Extra.flex_play (extra m q d) T)

include out

theorem RawClient.selector_close (client : RawClient (channel S W m) q D)
    {R : Ranking.Rule m q} (rule : Selects d R) (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (Family.cut q (Records.loss S (fun _ ↦ Data.unchanged)
        (fun z a _ ↦ rawPlayer q D a.val z) (repeatRule r R))) := by
  let N := Sampler.tries (Ranking.budget d)
  let u := printer p (FairRows.tries_time (Ranking.budget_time time))
  have x := client.expand p (extra_time p.size time)
  have a := Moving.raw_gate (Ranking.boxes b time) hk se out x.control u
    rule.fast (matches_plan r N rule)
  rw [Moving.raw_total] at a
  change Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S
    (Extra.expand (extra m q d) D)) _ at a
  rw [Extra.raw_total] at a
  refine Records.combine a ?_
  exact Ranking.estimate p hk rule pos (fun z a _ ↦ rawPlayer q (Extra.expand (extra m q d) D) a.val z)
    (fun z a v ↦ funext fun _ ↦ Extra.raw_play (extra m q d) D q z a v)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

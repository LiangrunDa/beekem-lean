module

public import Proofs.BeeKEM.PPT.Frontier.RankFinal
public import Proofs.BeeKEM.Security.FrontierEstimate

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Levels Phase.Private Phase.Private.Window
open Levels.Family.Disclosure.Reads
open Select.Meter (Actor)
open Oracle.RandomBits (clipped clipped_le)
open Batch.Path (diff)
open Lottery.Retry (mean)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q r d : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {p : Inputs S W m q r} {σ : Nat → Type}
    {U : Nat → Tagged P bits m q σ r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

namespace Ranking

private theorem control_tail (p : Inputs S W m q r) (hk : HKR S W)
    (u : Selects d (allTargets m q d)) (pos : ∀ z, 0 < d z)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (X : Nat → ∀ z, Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z))
    (Y : Nat → ∀ z, Fin (Phase.Private.count (tape m q r (Sampler.tries (budget d))) z) →
      Derived.Tagged (P z) (bits z) (m z) (q z))
    (agree : ∀ k z a v, Y k z (Extra.join r (extra m q d) z (a,v)) = X k z a)
    (lim : ∀ k z a tags, Game.QueryBound (X k z a tags) (q z+1)) :
    Residual.Close
      (Family.cut q (Moving.excluded S f (fun z k ↦ Y k z) (samples r (Sampler.tries (budget d)) u)))
      (fun z k ↦ let j := clipped q z k
        mean fun a ↦ diff (Groups.originalRate (Varying.positive q z) (S.K z) (S.e z) (f z)
          j (X j z a) (S.S z) (fun _ ↦ leftOut m q d z j))) := by
  have pq := bounded p.size.queries
  have pm := bounded p.size.members
  have low := (Records.active_sparse p hk).repeats pm pq (Varying.poly_height pq)
  have tiny : UniformSmall (fun z _ ↦ ENNReal.ofReal (1/(2:ℝ)^(z+1))) :=
    ⟨_,Lottery.Retry.exponential,fun _ _ _ ↦ le_rfl⟩
  have err := low.add tiny
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  refine ((err.add err).mul_poly (pq.add (PolyBound.const 1))).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have twice : clipped q z (clipped q z k) = j := min_eq_left (clipped_le q z k)
  dsimp only [Residual.magnitude,Family.cut,Moving.excluded]
  rw [twice,sample_loss S f (X j) (Sampler.tries (budget d)) u (Y j) (agree j)]
  have endpoint := congrFun (congrFun (collect (r := r) S f (X j) d (lim j)) z) j
  rw [← endpoint]
  apply Records.mean_bound (Phase.Private.positive r z)
  intro a i
  have step := Groups.publicMiss_repeat (Varying.positive q z) (S.K z) (S.e z) (f z) j
    (X j z a) i (S.S z) (u.trial z j i)
    (Nat.pow_pos (by decide)) (budget_pos pos z) (z+1)
    (fun _ _ _ ↦ u.dense z j i _)
  simp_rw [u.chosen] at step
  exact step

end Ranking

open Ranking

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
include b hk se

theorem FlexControl.tail_close (client : FlexControl (channel S W m) W U)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    Residual.Close (fun z k ↦ totalFlex (Varying.positive q) S (U (clipped q z k)) z k)
      (fun z k ↦ Many.flexGap (Varying.positive q) S (U (clipped q z k))
        (Ranking.leftOut m q d) z (clipped q z k)) := by
  let N := Sampler.tries (Ranking.budget d)
  let u := printer p (FairRows.tries_time (Ranking.budget_time time))
  let rule := allRule p.size time
  have x := client.expand p (extra_time p.size time)
  have a := Moving.flex_gate (Ranking.boxes b time) hk se x u rule.fast (matches_plan r N rule)
  rw [Moving.flex_total] at a
  simp only [Extra.flex_total] at a
  refine Records.combine a ?_
  exact Ranking.control_tail p hk rule pos (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (fun k z a ↦ flexPlayer (U k) a.val z)
    (fun k z a ↦ flexPlayer (Extra.expand (extra m q d) (U k)) a.val z)
    (fun k ↦ Extra.flex_play (extra m q d) (U k))
    (fun k z a ↦ Actor.tagged_limit (Phase.Private.fix (U k) a.val) z)

include out

theorem RawControl.tail_close (client : RawControl (channel S W m) q B)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    Residual.Close (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S
        (B (clipped q z k)) z k)
      (fun z k ↦ Many.rawGap (Varying.positive q) S (B (clipped q z k)) q
        (Ranking.leftOut m q d) z (clipped q z k)) := by
  let N := Sampler.tries (Ranking.budget d)
  let u := printer p (FairRows.tries_time (Ranking.budget_time time))
  let rule := allRule p.size time
  have x := client.expand p (extra_time p.size time)
  have a := Moving.raw_gate (Ranking.boxes b time) hk se out x u rule.fast (matches_plan r N rule)
  rw [Moving.raw_total] at a
  simp only [Extra.raw_total] at a
  refine Records.combine a ?_
  exact Ranking.control_tail p hk rule pos (fun _ ↦ Data.unchanged)
    (fun k z a _ ↦ rawPlayer q (B k) a.val z)
    (fun k z a _ ↦ rawPlayer q (Extra.expand (extra m q d) (B k)) a.val z)
    (fun k z a v ↦ funext fun _ ↦ Extra.raw_play (extra m q d) (B k) q z a v)
    (fun k z a _ ↦ Actor.originals_limit q (Phase.Private.fix (B k) a.val) z)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

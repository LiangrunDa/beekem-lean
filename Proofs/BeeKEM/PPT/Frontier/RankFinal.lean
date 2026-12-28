module

public import Proofs.BeeKEM.PPT.Frontier.RankCold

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

variable {d : Nat → Nat}

namespace Ranking

variable {X : Residual.Amount}

include ph room small

theorem flex_at_iff (p : Inputs S W m q r)
    (a : Residual.Close (totalFlex (Varying.positive q) S T) X) :
    FlexSecure hh S T ↔ UniformSmall (magnitude X) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← a.iff_small, ← Phase.Private.flex_eq]
  constructor
  · intro secure
    have ki := secure.1
    rw [flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T] at ki
    exact ki
  exact flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small T

theorem raw_at_iff (p : Inputs S W m q r)
    (a : Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D) X) :
    RawSecure hh S D q ↔ UniformSmall (magnitude X) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← a.iff_small, ← Phase.Private.raw_eq]
  constructor
  · intro secure
    have ki := secure.1
    rw [raw_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) D] at ki
    exact ki
  exact raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small D

end Ranking

include b hk se ph room small

theorem FlexClient.tail_iff (client : FlexClient (channel S W m) W T)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    FlexSecure hh S T ↔ UniformSmall (magnitude
      (Family.cut q (Many.flexGap (Varying.positive q) S T (leftOut m q d)))) :=
  Ranking.flex_at_iff ph room small p (client.tail_close b hk se pos time)

theorem FlexClient.cold_iff (client : FlexClient (channel S W m) W T) {e : Nat} (low : 3 ≤ e)
    (few : UniformSmall (mass q (Many.flexWeights (Varying.positive q) S T) (exceptional m q e))) :
    FlexSecure hh S T ↔ UniformSmall (magnitude
      (Family.cut q (Many.flexGap (Varying.positive q) S T (cold m q)))) :=
  Ranking.flex_at_iff ph room small p (client.cold_close b hk se low few)

theorem FlexClient.cold_iff_of_short (client : FlexClient (channel S W m) W T)
    (few : ∀ z, q z ≤ 6) :
    FlexSecure hh S T ↔ UniformSmall (magnitude
      (Family.cut q (Many.flexGap (Varying.positive q) S T (cold m q)))) :=
  client.cold_iff b hk se ph room small le_rfl (FrontierBound.short_mass _ few)

include out

theorem RawClient.tail_iff (client : RawClient (channel S W m) q D)
    (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary) :
    RawSecure hh S D q ↔ UniformSmall (magnitude
      (Family.cut q (Many.rawGap (Varying.positive q) S D q (leftOut m q d)))) :=
  Ranking.raw_at_iff ph room small p (client.tail_close b hk se out pos time)

theorem RawClient.cold_iff (client : RawClient (channel S W m) q D) {e : Nat} (low : 3 ≤ e)
    (few : UniformSmall (mass q (Many.rawWeights (Varying.positive q) S D q) (exceptional m q e))) :
    RawSecure hh S D q ↔ UniformSmall (magnitude
      (Family.cut q (Many.rawGap (Varying.positive q) S D q (cold m q)))) :=
  Ranking.raw_at_iff ph room small p (client.cold_close b hk se out low few)

theorem RawClient.cold_iff_of_short (client : RawClient (channel S W m) q D)
    (few : ∀ z, q z ≤ 6) :
    RawSecure hh S D q ↔ UniformSmall (magnitude
      (Family.cut q (Many.rawGap (Varying.positive q) S D q (cold m q)))) :=
  client.cold_iff b hk se out ph room small le_rfl (FrontierBound.short_mass _ few)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

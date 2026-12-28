module

public import Proofs.BeeKEM.PPT.Frontier.EndLaw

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

open FairRows
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

variable {d : Nat → Nat} (pos : ∀ z, 0 < d z)
    (time : ComputableInPolyTime d encUnary encUnary)
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Tagged P bits m q σ r}

include b hk se pos time

theorem FlexControl.scored (client : FlexControl (channel S W m) W U)
    (ok : Scored d (q := q) (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun a ↦ flexPlayer (U a))) :
    UniformSmall (magnitude (fun z k ↦ totalFlex (Varying.positive q) S (U (clipped q z k)) z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let H := (sampler m q r).plan d pos
  let V := fun a ↦ Extra.expand (Budget m q d) (U a)
  have run := client.fair b pos time false
  have gaps := (run.work (boxes b time) (rows_time time)).gaps hk se
  have pm := bounded p.size.members
  have pq := bounded p.size.queries
  have bound := Common.scale pq (Varying.poly_height pq) (bounded (rows_time time))
    (audit_flex_small pm pq H V false gaps)
    (H.flex_account (Varying.positive q) S V (fun _ ↦ Nat.lt_succ_self _))
  have inside := ok.finish pos
    (fun a j ↦ Actor.tagged_limit (fix (U a) j))
    (fun a z j v ↦ Extra.flex_play (Budget m q d) (U a) z j v) bound
  simpa only [V,Extra.flex_total] using inside

include out

theorem RawControl.scored (client : RawControl (channel S W m) q B)
    (ok : Scored d (q := q) (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun a j z _ ↦ rawPlayer q (B a) j z)) :
    UniformSmall (magnitude (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S (B (clipped q z k)) z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let H := (sampler m q r).plan d pos
  let V := fun a ↦ Extra.expand (Budget m q d) (B a)
  have run := client.fair b pos time false
  have gaps := (run.work (boxes b time) (rows_time time)).gaps hk se out
  have pm := bounded p.size.members
  have pq := bounded p.size.queries
  have bound := Common.scale pq (Varying.poly_height pq) (bounded (rows_time time))
    (audit_raw_small pm pq H V false gaps)
    (H.raw_account (Varying.positive q) S V (fun _ ↦ Nat.lt_succ_self _))
  have inside := ok.finish pos
    (fun a j z _ ↦ Actor.originals_limit q (fix (B a) j) z)
    (fun a z j v ↦ funext fun _ ↦ Extra.raw_play (Budget m q d) (B a) q z j v) bound
  simpa only [V,Extra.raw_total] using inside

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

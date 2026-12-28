module

public import Proofs.BeeKEM.PPT.Frontier.ClientMirror

public import Proofs.BeeKEM.PPT.Frontier.NestedGood
public import Proofs.BeeKEM.PPT.Frontier.NestedClient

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

open Pieces
open Inspect (skipMirror skipMirror_fast)

variable {d : Nat → Nat} {e : Nat} (pos : ∀ z, 0 < d z)
    (time : ComputableInPolyTime d encUnary encUnary)
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Tagged P bits m q σ r}

section
omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem Pieces.flex_filter (F : EndClient.Code) (U : Nat → Tagged P bits m q σ r) :
    (fun a ↦ flexPlayer (EndClient.flex F (U a) a)) =
      Pieces.filter F (fun a ↦ flexPlayer (U a)) :=
  funext fun a ↦ funext fun j ↦ funext fun z ↦ EndClient.flex_play F _ a j z

theorem Pieces.raw_filter (F : EndClient.Code) (q : Nat → Nat)
    (B : Nat → Phase.Private.Original P bits m σ r) :
    (fun a j z (_ : Wide.Slot (q z) → (P z).PK) ↦ rawPlayer q (EndClient.raw q F (B a) a) j z) =
      Pieces.filter F (q := q) (fun a j z _ ↦ rawPlayer q (B a) j z) :=
  funext fun a ↦ funext fun j ↦ funext fun z ↦ funext fun _ ↦ EndClient.raw_play F _ q a j z

end

include b hk se

theorem FlexControl.mirror_score (client : FlexControl (channel S W m) W U)
    (ok : Tested e (q := q) (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (fun a ↦ flexPlayer (U a))) :
    UniformSmall (magnitude (fun z k ↦ totalFlex (Varying.positive q) S (U (clipped q z k)) z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨u,host⟩ := Host.flexible p b
  have run := client.protocol channel_standard host (Inspect.flex_mirror p e false)
  have gaps := (run.work b (p.size.mirror e)).gaps hk se
  have pm := bounded p.size.members
  have pq := bounded p.size.queries
  have bound := Common.scale pq (Varying.poly_height pq) (bounded (p.size.mirror e))
    (audit_flex_small pm pq (mirrorBook m q e) U false gaps)
    ((mirrorBook m q e).flex_account (Varying.positive q) S U (fun _ ↦ Nat.lt_succ_self _))
  exact bound.iff_small.mpr (PPT.uniform_of_zero (mirror_zero r ok))

include out

theorem RawControl.mirror_score (client : RawControl (channel S W m) q B)
    (ok : Tested e (q := q) (Varying.positive q) S
      (fun _ ↦ Data.unchanged) (fun a j z _ ↦ rawPlayer q (B a) j z)) :
    UniformSmall (magnitude (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S (B (clipped q z k)) z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨u,host⟩ := Host.raw p b
  have run := client.protocol channel_standard host (Inspect.raw_mirror p e false)
  have gaps := (run.work b (p.size.mirror e)).gaps hk se out
  have pm := bounded p.size.members
  have pq := bounded p.size.queries
  have bound := Common.scale pq (Varying.poly_height pq) (bounded (p.size.mirror e))
    (audit_raw_small pm pq (mirrorBook m q e) B false gaps)
    ((mirrorBook m q e).raw_account (Varying.positive q) S B (fun _ ↦ Nat.lt_succ_self _))
  exact bound.iff_small.mpr (PPT.uniform_of_zero (mirror_zero r ok))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

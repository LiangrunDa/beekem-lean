module

public import Proofs.BeeKEM.PPT.Frontier.NestedOrigin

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

include b hk se pos time

theorem FlexControl.pieces (client : FlexControl (channel S W m) W U)
    (ok : Printed e d (q := q) (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun a ↦ flexPlayer (U a))) :
    UniformSmall (magnitude (fun z k ↦ totalFlex (Varying.positive q) S (U (clipped q z k)) z k)) := by
  apply flex_of_single (Varying.positive q) S U (bounded p.size.queries)
  apply (client.single p).mixed (e := e) (focusBoxes b) hk se pos time
  exact ok.mixed (fun k z j v ↦ funext (Single.flex_value (U k) k z j v))

theorem FlexClient.each_small (client : FlexClient (channel S W m) W T) (e : Nat) :
    UniformSmall (magnitude (fun z k ↦ totalFlex (Varying.positive q) S
      (EndClient.flex (scan m q d e) T (clipped q z k)) z k)) := by
  have control := client.control.filtered p (scan_fast p.size time e)
  apply control.pieces (e := e) b hk se pos time
  rw [flex_filter]
  exact Pieces.filtered e d (fun _ ↦ (fun j ↦ Actor.tagged_limit (fix T j)))

include ph room small in
theorem FlexClient.secure_of_printed (client : FlexClient (channel S W m) W T)
    (ok : Printed e d (q := q) (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun _ ↦ flexPlayer T)) :
    FlexSecure hh S T := by
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact client.control.pieces b hk se pos time ok

include out

theorem RawControl.pieces (client : RawControl (channel S W m) q B)
    (ok : Printed e d (q := q) (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun a j z _ ↦ rawPlayer q (B a) j z)) :
    UniformSmall (magnitude (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S (B (clipped q z k)) z k)) := by
  apply raw_of_single (Varying.positive q) S q B (bounded p.size.queries)
  apply (client.single p).mixed (e := e) (focusBoxes b) hk se out pos time
  exact ok.mixed (fun k z j v ↦ funext fun _ ↦ Single.raw_value (B k) q k z j v)

theorem RawClient.each_small (client : RawClient (channel S W m) q D) (e : Nat) :
    UniformSmall (magnitude (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S
      (EndClient.raw q (scan m q d e) D (clipped q z k)) z k)) := by
  have control := client.control.filtered p (scan_fast p.size time e)
  apply control.pieces (e := e) b hk se out pos time
  rw [raw_filter]
  exact Pieces.filtered e d (fun _ ↦ (fun j z _ ↦ Actor.originals_limit q (fix D j) z))

include ph room small in
theorem RawClient.secure_of_printed (client : RawClient (channel S W m) q D)
    (ok : Printed e d (q := q) (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun _ j z _ ↦ rawPlayer q D j z)) :
    RawSecure hh S D q := by
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact client.control.pieces b hk se out pos time ok

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

module

public import Proofs.BeeKEM.PPT.Frontier.CutBound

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

open Levels.Family.Disclosure
open Oracle.RandomBits (clipped_le clipped_pos)

include b hk se

theorem FlexClient.cut_close (client : FlexClient (channel S W m) W T) (e j f g : Nat) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (CutTape.scaled q (CutTape.flexLoss e j f g S T)) := by
  let V := EndClient.flex (CutTape.denied m q e j) T
  have inner : FlexControl (channel S W m) W V :=
    client.filtered p (neg_fast (scan_fast p.size (base_time j) e))
  refine CutTape.exchange (a := fun c z k ↦ totalFlex (Varying.positive q) S
      (CutTape.flex S c V (clipped q z k)) z k)
    (bounded p.size.queries) ?_ ?_ (client.restore_close b hk se e j)
  · exact fun c z k pos ↦ CutTape.flex_total (hh := Varying.positive q) S c V z k pos
  · exact fun c ↦ (inner.cut p c).miss_close (CutTape.boxes b) hk se f g

include ph room small in
theorem FlexClient.cut_bound (client : FlexClient (channel S W m) W T) (e j f g : Nat) :
    FlexBound hh S T (magnitude (CutTape.scaled q (CutTape.flexLoss e j f g S T))) := by
  apply flex_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact up_to_of_close (client.cut_close b hk se e j f g)

include out

theorem RawClient.cut_close (client : RawClient (channel S W m) q D) (e j f g : Nat) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (CutTape.scaled q (CutTape.rawLoss e j f g S D q)) := by
  let V := EndClient.raw q (CutTape.denied m q e j) D
  have inner : RawControl (channel S W m) q V :=
    client.filtered p (neg_fast (scan_fast p.size (base_time j) e))
  refine CutTape.exchange (a := fun c z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S
      (CutTape.raw S q c V (clipped q z k)) z k)
    (bounded p.size.queries) ?_ ?_ (client.restore_close b hk se out e j)
  · exact fun c z k pos ↦ CutTape.raw_total (hh := Varying.positive q) S q c V z k pos
  · exact fun c ↦ (inner.cut p c).miss_close (CutTape.boxes b) hk se out f g

include ph room small in
theorem RawClient.cut_bound (client : RawClient (channel S W m) q D) (e j f g : Nat) :
    RawBound hh S D q (magnitude (CutTape.scaled q (CutTape.rawLoss e j f g S D q))) := by
  apply raw_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact up_to_of_close (client.cut_close b hk se out e j f g)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

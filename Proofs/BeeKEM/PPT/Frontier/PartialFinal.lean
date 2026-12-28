module

public import Proofs.BeeKEM.PPT.Frontier.PartialSum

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

include b hk se ph room small

theorem FlexClient.restore_bound (client : FlexClient (channel S W m) W T) (e j : Nat) :
    FlexBound hh S T (magnitude (increments q (flexRestored e j S T))) := by
  apply flex_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact up_to_of_close (client.restore_close b hk se e j)

theorem FlexClient.restore_iff (client : FlexClient (channel S W m) W T) :
    FlexSecure hh S T ↔ ∀ i, ∃ e j,
      Accuracy i (magnitude (increments q (flexRestored e j S T))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  constructor
  · intro secure i
    have ki := secure.1
    rw [flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T, Phase.Private.flex_eq] at ki
    exact ⟨0,0,UniformSmall.iff_accuracy.mp
      ((client.restore_close b hk se 0 0).iff_small.mp ki) i⟩
  intro test
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  rw [Phase.Private.flex_eq]
  apply UpTo.all
  intro i
  obtain ⟨e,j,good⟩ := test i
  exact ⟨_,good,up_to_of_close (client.restore_close b hk se e j)⟩

theorem FlexClient.secure_of_steps (client : FlexClient (channel S W m) W T) {e j : Nat}
    (each : Disclosure.Single (flexRestored e j S T) q) : FlexSecure hh S T :=
  (client.restore_bound b hk se ph room small e j).secure
    (increments_small (bounded p.size.queries) each)

include out

theorem RawClient.restore_bound (client : RawClient (channel S W m) q D) (e j : Nat) :
    RawBound hh S D q (magnitude (increments q (rawRestored e j S D q))) := by
  apply raw_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact up_to_of_close (client.restore_close b hk se out e j)

theorem RawClient.restore_iff (client : RawClient (channel S W m) q D) :
    RawSecure hh S D q ↔ ∀ i, ∃ e j,
      Accuracy i (magnitude (increments q (rawRestored e j S D q))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  constructor
  · intro secure i
    have ki := secure.1
    rw [raw_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) D, Phase.Private.raw_eq] at ki
    exact ⟨0,0,UniformSmall.iff_accuracy.mp
      ((client.restore_close b hk se out 0 0).iff_small.mp ki) i⟩
  intro test
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  rw [Phase.Private.raw_eq]
  apply UpTo.all
  intro i
  obtain ⟨e,j,good⟩ := test i
  exact ⟨_,good,up_to_of_close (client.restore_close b hk se out e j)⟩

theorem RawClient.secure_of_steps (client : RawClient (channel S W m) q D) {e j : Nat}
    (each : Disclosure.Single (rawRestored e j S D q) q) : RawSecure hh S D q :=
  (client.restore_bound b hk se out ph room small e j).secure
    (increments_small (bounded p.size.queries) each)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

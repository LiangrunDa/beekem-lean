module

public import Proofs.BeeKEM.PPT.Frontier.FairGrowth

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

include b hk se ph room small

theorem FlexClient.outside_iff (client : FlexClient (channel S W m) W T)
    (matching : Matching (q := q) (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (flexOutside S T)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have eq := (client.outside_close b hk se matching).iff_small
  constructor
  · intro h
    have ki := h.1
    rw [flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T, Phase.Private.flex_eq] at ki
    exact eq.mp ki
  · intro h
    apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
      (bounded p.size.members) (bounded p.size.queries) ph small
    rw [Phase.Private.flex_eq]
    exact eq.mpr h

theorem FlexClient.secure_iff_of_short (client : FlexClient (channel S W m) W T)
    (short : PolyBound fun z ↦ 2^(q z+1)) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (flexOutside S T)) :=
  client.outside_iff b hk se ph room small
    (matching_of_short (fun j ↦ Actor.tagged_limit (fix T j)) short)

theorem FlexClient.secure_iff_of_log (client : FlexClient (channel S W m) W T)
    {e : Nat} (short : ∃ l, ∀ z ≥ l, q z ≤ e * Nat.log 2 z) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (flexOutside S T)) :=
  client.secure_iff_of_short b hk se ph room small (log_budget short)

include out

theorem RawClient.outside_iff (client : RawClient (channel S W m) q D)
    (matching : Matching (q := q) (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q D j z)) :
    RawSecure hh S D q ↔ UniformSmall (magnitude (rawOutside S D q)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have eq := (client.outside_close b hk se out matching).iff_small
  constructor
  · intro h
    have ki := h.1
    rw [raw_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) D, Phase.Private.raw_eq] at ki
    exact eq.mp ki
  · intro h
    apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
      (bounded p.size.members) (bounded p.size.queries) ph small
    rw [Phase.Private.raw_eq]
    exact eq.mpr h

theorem RawClient.secure_iff_of_short (client : RawClient (channel S W m) q D)
    (short : PolyBound fun z ↦ 2^(q z+1)) :
    RawSecure hh S D q ↔ UniformSmall (magnitude (rawOutside S D q)) :=
  client.outside_iff b hk se out ph room small
    (matching_of_short (fun j z _ ↦ Actor.originals_limit q (fix D j) z) short)

theorem RawClient.secure_iff_of_log (client : RawClient (channel S W m) q D)
    {e : Nat} (short : ∃ l, ∀ z ≥ l, q z ≤ e * Nat.log 2 z) :
    RawSecure hh S D q ↔ UniformSmall (magnitude (rawOutside S D q)) :=
  client.secure_iff_of_short b hk se out ph room small (log_budget short)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

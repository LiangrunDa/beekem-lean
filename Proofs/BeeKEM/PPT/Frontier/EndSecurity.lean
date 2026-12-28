module

public import Proofs.BeeKEM.PPT.Frontier.EndRate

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

open Levels.Family.Disclosure.Reads
open Oracle.RandomBits (clipped_le)

noncomputable def rawDenied (d : Nat → Nat) (S : Setup P bits)
    (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat) : Residual.Amount :=
  fun z k ↦ Many.rawGap (Varying.positive q) S D q (EndClient.denied m q d) z (clipped q z k)

noncomputable def flexDenied (d : Nat → Nat) (S : Setup P bits)
    (T : Tagged P bits m q σ r) : Residual.Amount :=
  fun z k ↦ Many.flexGap (Varying.positive q) S T (EndClient.denied m q d) z (clipped q z k)

variable {d : Nat → Nat} (pos : ∀ z, 0 < d z) (time : ComputableInPolyTime d encUnary encUnary)

include b hk se pos time

theorem FlexClient.denied_close (client : FlexClient (channel S W m) W T) :
    Residual.Close (totalFlex (Varying.positive q) S T) (flexDenied d S T) := by
  have filter := client.filtered p (EndClient.sieve_fast p.size time)
  have inside := filter.scored b hk se pos time (EndClient.flex_scored d (Varying.positive q) S T)
  have eq : (fun z k ↦ totalFlex (Varying.positive q) S T z k - flexDenied d S T z k) =
      (fun z k ↦ totalFlex (Varying.positive q) S (EndClient.flex (EndClient.sieve m q d) T (clipped q z k)) z k) := by
    funext z k
    dsimp only [flexDenied]
    rw [EndClient.flex_clip (Varying.positive q) S T,
      EndClient.flex_split d (Varying.positive q) S T, add_sub_cancel_left,
      EndClient.flex_clip (Varying.positive q) S (EndClient.flex (EndClient.sieve m q d) T (clipped q z k)),
      EndClient.flex_covered d (Varying.positive q) S T _ _ (clipped_le _ _ _)]
  unfold Residual.Close
  rw [eq]
  exact inside

include ph room small in
theorem FlexClient.denied_bound (client : FlexClient (channel S W m) W T) :
    FlexBound hh S T (magnitude (flexDenied d S T)) := by
  apply flex_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact up_to_of_close (client.denied_close b hk se pos time)

include ph room small in
theorem FlexClient.denied_iff (client : FlexClient (channel S W m) W T) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (flexDenied d S T)) := by
  refine ⟨fun secure ↦ ?_,(client.denied_bound b hk se ph room small pos time).secure⟩
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki := secure.1
  rw [flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T, Phase.Private.flex_eq] at ki
  exact (client.denied_close b hk se pos time).iff_small.mp ki

include out

theorem RawClient.denied_close (client : RawClient (channel S W m) q D) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D) (rawDenied d S D q) := by
  have filter := client.filtered p (EndClient.sieve_fast p.size time)
  have inside := filter.scored b hk se out pos time (EndClient.raw_scored d (Varying.positive q) S D q)
  have eq : (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S D z k - rawDenied d S D q z k) =
      (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S (EndClient.raw q (EndClient.sieve m q d) D (clipped q z k)) z k) := by
    funext z k
    dsimp only [rawDenied]
    rw [EndClient.raw_clip (Varying.positive q) S D q,
      EndClient.raw_split d (Varying.positive q) S D q, add_sub_cancel_left,
      EndClient.raw_clip (Varying.positive q) S (EndClient.raw q (EndClient.sieve m q d) D (clipped q z k)) q,
      EndClient.raw_covered d (Varying.positive q) S D q _ _ (clipped_le _ _ _)]
  unfold Residual.Close
  rw [eq]
  exact inside

include ph room small in
theorem RawClient.denied_bound (client : RawClient (channel S W m) q D) :
    RawBound hh S D q (magnitude (rawDenied d S D q)) := by
  apply raw_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact up_to_of_close (client.denied_close b hk se out pos time)

include ph room small in
theorem RawClient.denied_iff (client : RawClient (channel S W m) q D) :
    RawSecure hh S D q ↔ UniformSmall (magnitude (rawDenied d S D q)) := by
  refine ⟨fun secure ↦ ?_,(client.denied_bound b hk se out ph room small pos time).secure⟩
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki := secure.1
  rw [raw_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) D, Phase.Private.raw_eq] at ki
  exact (client.denied_close b hk se out pos time).iff_small.mp ki

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

module

public import Proofs.BeeKEM.PPT.Frontier.NestedRate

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
open Levels.Family.Disclosure.Reads
open Oracle.RandomBits (clipped_le)

noncomputable def rawMiss (e j : Nat) (S : Setup P bits)
    (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat) : Residual.Amount :=
  fun z k ↦ Many.rawGap (Varying.positive q) S D q
    (missed m q (trialsBase j) e) z (clipped q z k)

noncomputable def flexMiss (e j : Nat) (S : Setup P bits)
    (T : Tagged P bits m q σ r) : Residual.Amount :=
  fun z k ↦ Many.flexGap (Varying.positive q) S T
    (missed m q (trialsBase j) e) z (clipped q z k)

include b hk se

theorem FlexClient.miss_close (client : FlexClient (channel S W m) W T) (e j : Nat) :
    Residual.Close (totalFlex (Varying.positive q) S T) (flexMiss e j S T) := by
  have inside := client.each_small b hk se (base_pos j) (base_time j) e
  have eq : (fun z k ↦ totalFlex (Varying.positive q) S T z k - flexMiss e j S T z k) =
      (fun z k ↦ totalFlex (Varying.positive q) S
        (EndClient.flex (scan m q (trialsBase j) e) T (clipped q z k)) z k) := by
    funext z k
    rw [flex_partition (Varying.positive q) S T (scan m q (trialsBase j) e)]
    have last : totalFlex (Varying.positive q) S
        (EndClient.flex (neg (scan m q (trialsBase j) e)) T (clipped q z k)) z k =
        flexMiss e j S T z k := by
      rw [EndClient.flex_clip (Varying.positive q) S (EndClient.flex (neg (scan m q (trialsBase j) e)) T (clipped q z k))]
      exact flex_missed e _ (Varying.positive q) S T _ _ (clipped_le _ _ _)
    rw [last, add_sub_cancel_right]
  unfold Residual.Close
  rw [eq]
  exact inside

include ph room small in
theorem FlexClient.miss_bound (client : FlexClient (channel S W m) W T) (e j : Nat) :
    FlexBound hh S T (magnitude (flexMiss e j S T)) := by
  apply flex_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact up_to_of_close (client.miss_close b hk se e j)

include ph room small in
theorem FlexClient.miss_iff (client : FlexClient (channel S W m) W T) :
    FlexSecure hh S T ↔ ∀ i, ∃ e j, Accuracy i (magnitude (flexMiss e j S T)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  constructor
  · intro secure i
    have ki := secure.1
    rw [flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T, Phase.Private.flex_eq] at ki
    exact ⟨0,0,UniformSmall.iff_accuracy.mp
      ((client.miss_close b hk se 0 0).iff_small.mp ki) i⟩
  intro test
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  rw [Phase.Private.flex_eq]
  apply UpTo.all
  intro i
  obtain ⟨e,j,good⟩ := test i
  exact ⟨_,good,up_to_of_close (client.miss_close b hk se e j)⟩

include out

theorem RawClient.miss_close (client : RawClient (channel S W m) q D) (e j : Nat) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D) (rawMiss e j S D q) := by
  have inside := client.each_small b hk se out (base_pos j) (base_time j) e
  have eq : (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S D z k - rawMiss e j S D q z k) =
      (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S
        (EndClient.raw q (scan m q (trialsBase j) e) D (clipped q z k)) z k) := by
    funext z k
    rw [raw_partition (Varying.positive q) S D q (scan m q (trialsBase j) e)]
    have last : totalRaw m q (Varying.height q) (Varying.positive q) S
        (EndClient.raw q (neg (scan m q (trialsBase j) e)) D (clipped q z k)) z k =
        rawMiss e j S D q z k := by
      rw [EndClient.raw_clip (Varying.positive q) S (EndClient.raw q (neg (scan m q (trialsBase j) e)) D (clipped q z k)) q]
      exact raw_missed e _ (Varying.positive q) S D q _ _ (clipped_le _ _ _)
    rw [last, add_sub_cancel_right]
  unfold Residual.Close
  rw [eq]
  exact inside

include ph room small in
theorem RawClient.miss_bound (client : RawClient (channel S W m) q D) (e j : Nat) :
    RawBound hh S D q (magnitude (rawMiss e j S D q)) := by
  apply raw_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact up_to_of_close (client.miss_close b hk se out e j)

include ph room small in
theorem RawClient.miss_iff (client : RawClient (channel S W m) q D) :
    RawSecure hh S D q ↔ ∀ i, ∃ e j, Accuracy i (magnitude (rawMiss e j S D q)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  constructor
  · intro secure i
    have ki := secure.1
    rw [raw_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) D, Phase.Private.raw_eq] at ki
    exact ⟨0,0,UniformSmall.iff_accuracy.mp
      ((client.miss_close b hk se out 0 0).iff_small.mp ki) i⟩
  intro test
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  rw [Phase.Private.raw_eq]
  apply UpTo.all
  intro i
  obtain ⟨e,j,good⟩ := test i
  exact ⟨_,good,up_to_of_close (client.miss_close b hk se out e j)⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

module

public import Proofs.BeeKEM.PPT.Frontier.EditTable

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

open Layers Records MeasureTheory IdealSecret SingleChallenge Batch.Path
open Oracle.RandomBits (clipped_pos clipped_le)
open Lottery.Retry (mean)
variable {G : Layers.Plans m q (Varying.height q) L r} {C : Criteria m q r}

include b hk se

theorem FlexClient.edit_close (client : FlexClient (channel S W m) W T) (d : Nat) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (Family.cut q (Records.loss S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z) (Edits.covers m q r d))) :=
  client.record_close b hk se (Edits.table p d).print (Edits.table p d).correct

include ph room small in
theorem FlexClient.edit_iff (client : FlexClient (channel S W m) W T) :
    FlexSecure hh S T ↔ ∀ i, ∃ d, Accuracy i
      (magnitude (Family.cut q (Records.loss S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (fun z a ↦ flexPlayer T a.val z) (Edits.covers m q r d)))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  constructor
  · intro secure i
    have ki := secure.1
    rw [flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T,
      Phase.Private.flex_eq] at ki
    exact ⟨0,UniformSmall.iff_accuracy.mp ((client.edit_close b hk se 0).iff_small.mp ki) i⟩
  intro test
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  rw [Phase.Private.flex_eq]
  apply UpTo.all
  intro i
  obtain ⟨d,acc⟩ := test i
  exact ⟨_,acc,up_to_of_close (client.edit_close b hk se d)⟩

include out

theorem RawClient.edit_close (client : RawClient (channel S W m) q D) (d : Nat) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (Family.cut q (Records.loss S (fun _ ↦ Data.unchanged)
        (fun z a _ ↦ rawPlayer q D a.val z) (Edits.covers m q r d))) :=
  client.record_close b hk se out (Edits.table p d).print (Edits.table p d).correct

include ph room small in
theorem RawClient.edit_iff (client : RawClient (channel S W m) q D) :
    RawSecure hh S D q ↔ ∀ i, ∃ d, Accuracy i
      (magnitude (Family.cut q (Records.loss S (fun _ ↦ Data.unchanged)
        (fun z a _ ↦ rawPlayer q D a.val z) (Edits.covers m q r d)))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  constructor
  · intro secure i
    have ki := secure.1
    rw [raw_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) D,
      Phase.Private.raw_eq] at ki
    exact ⟨0,UniformSmall.iff_accuracy.mp ((client.edit_close b hk se out 0).iff_small.mp ki) i⟩
  intro test
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  rw [Phase.Private.raw_eq]
  apply UpTo.all
  intro i
  obtain ⟨d,acc⟩ := test i
  exact ⟨_,acc,up_to_of_close (client.edit_close b hk se out d)⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

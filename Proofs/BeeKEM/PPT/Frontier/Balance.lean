module

public import Proofs.BeeKEM.PPT.Frontier.Precision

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

theorem up_to_of_close {f g : Residual.Amount} (close : Residual.Close f g) :
    UpTo (magnitude f) (magnitude g) := by
  refine ⟨_,close,fun z k _ ↦ ?_⟩
  rw [add_comm]
  simp only [magnitude, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sub_add_cancel] using abs_add_le (f z k - g z k) (g z k)

include b hk se

theorem FlexClient.balance (client : FlexClient (channel S W m) W T)
    (rows : Inspect.RowsCode r H) (time : ComputableInPolyTime L encUnary encUnary) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (H.residual (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun _ ↦ flexPlayer T)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have gaps := ((client.simulate b rows false).work b time).gaps hk se
  have pm := bounded p.size.members
  have pq := bounded p.size.queries
  exact Common.scale pq (Varying.poly_height pq) (bounded time)
    (audit_flex_small pm pq H (fun _ ↦ T) false gaps)
    (H.flex_account (Varying.positive q) S (fun _ ↦ T) (fun _ ↦ Nat.lt_succ_self _))

theorem FlexClient.residual_iff (client : FlexClient (channel S W m) W T)
    (rows : Inspect.RowsCode r H) (time : ComputableInPolyTime L encUnary encUnary) :
    UniformSmall (flexKI S (Varying.positive q) T) ↔ UniformSmall (magnitude (H.residual (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun _ ↦ flexPlayer T))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact (client.balance b hk se rows time).iff_small

include ph room small in
theorem FlexClient.secure_of_signed_approx (client : FlexClient (channel S W m) W T)
    (test : ∀ d, ∃ (L w : Nat → Nat) (H : Book m q L w),
      ComputableInPolyTime L encUnary encUnary ∧ Nonempty (Inspect.RowsCode r H) ∧
      Accuracy d (magnitude (H.residual (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun _ ↦ flexPlayer T)))) :
    FlexSecure hh S T := by
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  apply UpTo.all
  intro d
  obtain ⟨L,w,H,time,⟨rows⟩,acc⟩ := test d
  exact ⟨_,acc,up_to_of_close (client.balance b hk se rows time)⟩

include out

theorem RawClient.balance (client : RawClient (channel S W m) q D)
    (rows : Inspect.RowsCode r H) (time : ComputableInPolyTime L encUnary encUnary) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (H.residual (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun _ j z _ ↦ rawPlayer q D j z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have gaps := ((client.simulate b rows false).work b time).gaps hk se out
  have pm := bounded p.size.members
  have pq := bounded p.size.queries
  exact Common.scale pq (Varying.poly_height pq) (bounded time)
    (audit_raw_small pm pq H (fun _ ↦ D) false gaps)
    (H.raw_account (Varying.positive q) S (fun _ ↦ D) (fun _ ↦ Nat.lt_succ_self _))

theorem RawClient.residual_iff (client : RawClient (channel S W m) q D)
    (rows : Inspect.RowsCode r H) (time : ComputableInPolyTime L encUnary encUnary) :
    UniformSmall (rawKI S (Varying.positive q) D q) ↔ UniformSmall (magnitude (H.residual (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun _ j z _ ↦ rawPlayer q D j z))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact (client.balance b hk se out rows time).iff_small

include ph room small in
theorem RawClient.secure_of_signed_approx (client : RawClient (channel S W m) q D)
    (test : ∀ d, ∃ (L w : Nat → Nat) (H : Book m q L w),
      ComputableInPolyTime L encUnary encUnary ∧ Nonempty (Inspect.RowsCode r H) ∧
      Accuracy d (magnitude (H.residual (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun _ j z _ ↦ rawPlayer q D j z)))) :
    RawSecure hh S D q := by
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  apply UpTo.all
  intro d
  obtain ⟨L,w,H,time,⟨rows⟩,acc⟩ := test d
  exact ⟨_,acc,up_to_of_close (client.balance b hk se out rows time)⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

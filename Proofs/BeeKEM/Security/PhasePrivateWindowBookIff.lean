module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookAccount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r L W : Nat → Nat} {σ : Nat → Type}

open Pack (Feature Online)
open Pack.Meter (Slicer)
open Pack.Keyed.Meter (Routine)
open Prune.Meter (onlineCost)
open Cost (Tick)
open RandomBits (clipped)
open Filtered.Direct (cuts schedule)

namespace Book

variable (H : Book m q L W) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Residual (magnitude Amount)
open Phase.Auto (BoundAt Estimate)
open scoped ENNReal

theorem raw_constant (active : RawFast q A) : RawReady q (fun _ ↦ A) := by
  obtain ⟨⟨p,hp,c⟩,u,hu,d⟩ := active
  exact ⟨⟨p,hp,fun _ ↦ c⟩,u,hu,fun _ ↦ d⟩

theorem flex_constant (active : FlexFast T) : FlexReady (fun _ ↦ T) := by
  obtain ⟨⟨p,hp,c⟩,u,hu,d⟩ := active
  exact ⟨⟨p,hp,fun _ ↦ c⟩,u,hu,fun _ ↦ d⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {unit : Nat → Nat}
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit) (pL : PolyBound L) (fast : H.Fast)

include room ok pm pq ph pr pu pL fast

theorem raw_close
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw H hh S (fun _ ↦ A) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw H hh S (fun _ ↦ A) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw H hh S (fun _ ↦ A) unit)))
    (active : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A) (H.residual hh S (fun _ ↦ Data.unchanged) r (fun _ j z _ ↦ rawPlayer q A j z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact Common.scale pq ph pL
    (H.raw_reduction hh S (fun _ ↦ A) ok pm pq ph pr pu pL fast hk se out
      (raw_constant A active) false)
    (H.raw_account hh S (fun _ ↦ A) room)

theorem raw_iff
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw H hh S (fun _ ↦ A) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw H hh S (fun _ ↦ A) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw H hh S (fun _ ↦ A) unit)))
    (active : RawFast q A) :
    UniformSmall (rawKI S hh A q) ↔
    UniformSmall (magnitude (H.residual hh S (fun _ ↦ Data.unchanged) r (fun _ j z _ ↦ rawPlayer q A j z))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [raw_eq]
  exact (H.raw_close hh S A room ok pm pq ph pr pu pL fast hk se out active).iff_small

theorem flex_close
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex H hh S (fun _ ↦ T) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex H hh S (fun _ ↦ T) unit)))
    (active : FlexFast T) :
    Residual.Close (totalFlex hh S T) (H.residual hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun _ ↦ flexPlayer T)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact Common.scale pq ph pL
    (H.flex_reduction hh S (fun _ ↦ T) ok pm pq ph pr pu pL fast hk se
      (flex_constant T active) false)
    (H.flex_account hh S (fun _ ↦ T) room)

theorem flex_iff
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex H hh S (fun _ ↦ T) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex H hh S (fun _ ↦ T) unit)))
    (active : FlexFast T) :
    UniformSmall (flexKI S hh T) ↔
    UniformSmall (magnitude (H.residual hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun _ ↦ flexPlayer T))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [flex_eq]
  exact (H.flex_close hh S T room ok pm pq ph pr pu pL fast hk se active).iff_small

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window

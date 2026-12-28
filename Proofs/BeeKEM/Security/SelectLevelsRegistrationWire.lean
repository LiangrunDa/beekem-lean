module

public import Proofs.BeeKEM.Security.SelectLevelsRegistrationSetup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

open Registration

variable {ι : Type*} {F : ι → Paper.Menu P} {reveal : Bool} {S : Setup P bits}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, MeasurableSingletonClass (P z).SK]

def WireRegistration (B : Paper.Wire S) (q : Nat → Nat) (reveal : Bool)
    (F : ι → Paper.Menu P) : Prop :=
  Paper.HKR B.source reveal
    (addTest (bits := bits) (fun _ ↦ id) (fun _ ↦ 1) (B.registeredTests q F)) ∧
  Paper.CPA B.source (Atomic.length B.family bits) (B.cipherTests q F)

variable [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]

theorem wire_coincidence (B : Paper.Wire S) (z : Nat) :
    Groups.coincidence (B.source z) = Groups.coincidence (S.S z) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have law := (B.format z).pair_preserving (S.S z)
  exact ((law.prod law).measure_preimage
    (Groups.same_measurable (P := B.family z)).nullMeasurableSet).symm

theorem wire_registration_iff (B : Paper.Wire S) :
    WireRegistration B q reveal F ↔ B.Secure q reveal F ∧ ActiveSparse S := by
  have proj (z) : MeasurePreserving (id : (B.family z).DK → Bits (bits z))
      (B.source z).keys (uniform (bits z)) := MeasurePreserving.id _
  rw [WireRegistration,Registration.added_iff _ B.source proj (PolyBound.const 1)]
  simp only [wire_coincidence]
  exact ⟨fun ⟨⟨hk,small⟩,se⟩ ↦ ⟨⟨hk,se⟩,small⟩,
    fun ⟨core,small⟩ ↦ ⟨⟨core.hk,small⟩,core.se⟩⟩

variable [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

theorem wire_iff_registered {B : Paper.Wire S} (ok : S.Fast) (pq : PolyBound q) (cheap : B.Fast) :
    WireRegistration B q reveal F ↔ WithRegistration S q reveal F := by
  rw [wire_registration_iff,Paper.Wire.core_iff ok pq cheap,withRegistration_iff ok.bits]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

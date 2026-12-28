module

public import Proofs.BeeKEM.Security.SelectLevelsRegistrationBook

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

def ActiveSparse (S : Setup P bits) : Prop :=
  Negligible fun z ↦ active (bits z) (Groups.coincidence (S.S z))

theorem Sparse.active_sparse (yes : Sparse S) : ActiveSparse S := by
  apply Negligible.mono yes
  intro z
  unfold active
  split
  · exact bot_le
  exact le_rfl

theorem sparse_iff_active (pos : ∃ a, ∀ z ≥ a, 0 < bits z) :
    Sparse S ↔ ActiveSparse S := by
  refine ⟨Sparse.active_sparse,?_⟩
  intro yes d
  obtain ⟨a,ha⟩ := pos
  obtain ⟨j,limit⟩ := yes d
  refine ⟨max a j,fun z hz ↦ ?_⟩
  obtain ⟨lo,hi⟩ := max_le_iff.mp hz
  simpa only [active,ite_eq_right (ha z lo).ne'] using limit z hi

def WithRegistration (S : Setup P bits) (q : Nat → Nat) (reveal : Bool)
    (F : ι → Paper.Menu P) : Prop :=
  Paper.HKR S.S reveal (addTest S.enc bits (Paper.Menu.primary S q F)) ∧
  Paper.CPA S.S (Atomic.length P bits) (Paper.Menu.encryptions S q F)

variable [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem withRegistration_iff (pb : PolyBound bits) :
    WithRegistration S q reveal F ↔ Paper.Menu.Core S q reveal F ∧ ActiveSparse S := by
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [WithRegistration,Registration.added_iff S.enc S.S S.uniformKey pb]
  exact ⟨fun ⟨⟨hk,small⟩,se⟩ ↦ ⟨⟨hk,se⟩,small⟩,
    fun ⟨core,small⟩ ↦ ⟨⟨core.hk,small⟩,core.se⟩⟩

theorem registered_iff (pb : PolyBound bits) (pos : ∃ a, ∀ z ≥ a, 0 < bits z) :
    WithRegistration S q reveal F ↔ Paper.Menu.Core S q reveal F ∧ Sparse S := by
  rw [withRegistration_iff pb,sparse_iff_active pos]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

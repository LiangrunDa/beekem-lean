module

public import Proofs.BeeKEM.Security.SelectLevelsRegistrationError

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

def SmallOn (bits : Nat → Nat) (p : Nat → Nat → ℝ≥0∞) :=
  UniformSmall fun z k ↦ active (bits z) (p z k)

theorem small_on {p : Nat → Nat → ℝ≥0∞} (yes : UniformSmall p) :
    SmallOn bits p := by
  apply yes.mono
  intro z k _
  unfold active
  split
  · exact bot_le
  exact le_rfl

theorem on_iff {p : Nat → Nat → ℝ≥0∞} (pos : ∃ a, ∀ z ≥ a, 0 < bits z) :
    SmallOn bits p ↔ UniformSmall p := by
  refine ⟨?_,small_on⟩
  rintro ⟨δ,tiny,le⟩
  obtain ⟨a,ha⟩ := pos
  refine ⟨fun z ↦ if z < a then ⊤ else δ z,?_,?_⟩
  · intro d
    obtain ⟨j,limit⟩ := tiny d
    refine ⟨max a j,fun z hz ↦ ?_⟩
    obtain ⟨lo,hi⟩ := max_le_iff.mp hz
    simpa only [ite_eq_right (not_lt.mpr lo)] using limit z hi
  intro z k hk
  change p z k ≤ if z < a then ⊤ else δ z
  split
  · exact le_top
  next late => simpa only [active,ite_eq_right (ha z (not_lt.mp late)).ne'] using le z k hk

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

abbrev flexCovered (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : FlexCase P bits m q) :=
  Admission.Compact T.d (fun e ↦ SmallOn bits (flexMass hh S T e))

theorem flex_covered_iff (pos : ∃ a, ∀ z ≥ a, 0 < bits z) (T : FlexCase P bits m q) :
    flexCovered hh S T ↔ flexCompact hh S T := by
  simp only [flexCovered,flexCompact,Admission.Compact,on_iff pos]

theorem flex_covered_of_support (T : FlexCase P bits m q) {p : PublicEvent m}
    (yes : Admission.Common T.d p) (all : flexSupports hh S T p) :
    flexCovered hh S T :=
  ⟨p,yes,small_on (flex_mass_zero hh S T all)⟩

abbrev rawCovered (hh : ∀ z, 0 < h z) (S : Setup P bits) (A : RawCase P bits m q) :=
  Admission.Compact A.d (fun e ↦ SmallOn bits (rawMass hh S A e))

theorem raw_covered_iff (pos : ∃ a, ∀ z ≥ a, 0 < bits z) (A : RawCase P bits m q) :
    rawCovered hh S A ↔ rawCompact hh S A := by
  simp only [rawCovered,rawCompact,Admission.Compact,on_iff pos]

theorem raw_covered_of_support (A : RawCase P bits m q) {p : PublicEvent m}
    (yes : Admission.Common A.d p) (all : rawSupports hh S A p) :
    rawCovered hh S A :=
  ⟨p,yes,small_on (raw_mass_zero hh S A all)⟩

variable [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]

theorem ActiveSparse.repeats (sparse : ActiveSparse S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) :
    UniformSmall (fun z _ ↦ active (bits z) (Groups.repeats (S.S z) (m z) (q z) (h z))) := by
  have nc := Wide.Correct.count_poly pm pq ph
  have low : UniformSmall (fun z _ ↦ active (bits z) (Groups.coincidence (S.S z))) :=
    ⟨_,sparse,fun _ _ _ ↦ le_rfl⟩
  refine (low.mul_poly (nc.mul nc)).mono fun z _ _ ↦ ?_
  unfold active
  by_cases zero : bits z = 0
  · simp [zero]
  simp only [ite_eq_right zero]
  exact Groups.repeats_le _ _ _ _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

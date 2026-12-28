module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesCompare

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

namespace VolumeBooks

open Volumes (pool possible localCrop narrow)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)
open Prefixes (onEligible)

variable {R : Nat → Nat} {d : Target.Selectors m q} {p : PublicEvent m} {z k : Nat}
    {t : Transcript (User (m z))}

def individual (R : Nat → Nat) (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ H J, onEligible d p (affordable R d H J)

def uniform (R : Nat → Nat) (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ H J, onEligible d p (present R d H J)

def sampled (R : Nat → Nat) (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ H J : IntervalBudget, onEligible d p fun z k t ↦
    localCrop (Varying.positive q z) (H.amount z) (J.amount z) k (R z) (d z).2.2.1 t

def bands (R : Nat → Nat) (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ r, ∃ J : IntervalBudget, onEligible d p fun z k t ↦
    narrow (Varying.positive q z) r (J.amount z) k (R z) (d z).2.2.1 t

theorem individual.uniform (pm : PolyBound m) (pq : PolyBound q) (yes : individual R d p) :
    uniform R d p := by
  obtain ⟨H,J,all⟩ := yes
  exact ⟨H,scale pm pq H J,fun z k pos le t need ↦
    afford pm pq H J d (all z k pos le t need)⟩

theorem uniform.individual (pq : PolyBound q) (yes : uniform R d p) : individual R d p := by
  obtain ⟨H,J,all⟩ := yes
  let K : IntervalBudget := ⟨_,(pq.add (PolyBound.const 2)).add H.poly,
    fun z ↦ Nat.add_pos_right _ (H.pos z)⟩
  refine ⟨K,J,fun z k pos le t need ↦ ?_⟩
  exact (Volumes.of_dense (all z k pos le t need)).mono
    (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) le_rfl le_rfl

theorem uniform_iff (pm : PolyBound m) (pq : PolyBound q) :
    uniform R d p ↔ individual R d p :=
  ⟨uniform.individual pq,individual.uniform pm pq⟩

theorem bands.sampled (pq : PolyBound q) (yes : bands R d p) : sampled R d p := by
  obtain ⟨r,J,all⟩ := yes
  exact ⟨band pq r,J,fun z k pos le t need ↦
    (all z k pos le t need).localCrop need.2.1⟩

theorem sampled.individual (pq : PolyBound q) (yes : sampled R d p) : individual R d p := by
  obtain ⟨H,J,all⟩ := yes
  exact ⟨H,adapt pq J,fun z k pos le t need ↦
    (all z k pos le t need).possible need.2.1⟩

theorem sampled_zero (pq : PolyBound q) :
    sampled (fun _ ↦ 0) d p ↔ individual (fun _ ↦ 0) d p := by
  refine ⟨sampled.individual pq,?_⟩
  rintro ⟨H,J,all⟩
  exact ⟨H,J,fun z k pos le t need ↦
    Volumes.possible.localCrop need.2.1 (all z k pos le t need)⟩

theorem individual.common (pm : PolyBound m) (pq : PolyBound q) (D : EditBudget q R)
    (yes : individual R d p) : Admission.Common d p := by
  obtain ⟨H,J,all⟩ := yes
  apply (Admission.paid_iff pm pq D).mpr
  exact ⟨refs pm pq H (scale pm pq H J),fun z k pos le t need ↦
    near pm pq H _ d (afford pm pq H J d (all z k pos le t need))⟩

theorem bands.common (pm : PolyBound m) (pq : PolyBound q) (D : EditBudget q R)
    (yes : bands R d p) : Admission.Common d p :=
  ((yes.sampled pq).individual pq).common pm pq D

end VolumeBooks

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

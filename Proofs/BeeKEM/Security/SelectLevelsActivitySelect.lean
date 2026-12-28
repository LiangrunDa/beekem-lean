module

public import Proofs.BeeKEM.Security.SelectLevelsActivityHigh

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

namespace Exclusion

open Attention (Law Diffuse eligible mass)
open Finset

variable {W : Law m} {p r : PublicEvent m} {d : Target.Selectors m q}
    {I : Nat → PublicEvent m} {U : Nat → Nat}

theorem common_or (pm : PolyBound m) (pq : PolyBound q)
    (left : Admission.Common d p) (right : Admission.Common d r) :
    Admission.Common d (fun z k t ↦ p z k t ∨ r z k t) := by
  obtain ⟨X,first⟩ := (Admission.common_iff pm pq).mp left
  obtain ⟨Y,second⟩ := (Admission.common_iff pm pq).mp right
  let C : References m q := ⟨_,X.poly.add Y.poly,fun z k a ↦
    Sum.elim (X.table z k) (Y.table z k) (finSumFinEquiv.symm a)⟩
  apply (Admission.common_iff pm pq).mpr
  refine ⟨C,?_⟩
  rintro z k pos le t ⟨yes|yes,need⟩
  · obtain ⟨a,ha⟩ := first z k pos le t ⟨yes,need⟩
    refine ⟨finSumFinEquiv (.inl a),?_⟩
    simpa only [C,Equiv.symm_apply_apply,Sum.elim_inl] using ha
  obtain ⟨a,ha⟩ := second z k pos le t ⟨yes,need⟩
  refine ⟨finSumFinEquiv (.inr a),?_⟩
  simpa only [C,Equiv.symm_apply_apply,Sum.elim_inr] using ha

def together (d : Target.Selectors m q) (I : Nat → PublicEvent m) (a : Nat) : PublicEvent m :=
  fun z k t ↦ charges d a z k t ∨ I a z k t

theorem together_common (pm : PolyBound m) (pq : PolyBound q)
    (common : ∀ a, Admission.Common d (I a)) (a : Nat) :
    Admission.Common d (together d I a) :=
  common_or pm pq (charges_common d pm pq a) (common a)

def restricts (d : Target.Selectors m q) (I : Nat → PublicEvent m)
    (U : Nat → Nat) (p : PublicEvent m) :=
  ∀ z k t, p z k t → high d U z k t ∧ avoids I U z k t

theorem restricts_rest (iso : Diffuse W d p) : restricts d I U (rest p (together d I) U) := by
  rintro z k t ⟨yes,no⟩
  exact ⟨avoids_high (iso.1 z k t yes) (fun a low paid ↦ no a low (.inl paid)),
    fun a low easy ↦ no a low (.inr easy)⟩

theorem select (pm : PolyBound m) (pq : PolyBound q) (iso : Diffuse W d p)
    (common : ∀ a, Admission.Common d (I a)) {F : Spot.Score m}
    (dom : ∀ z k, Spot.Dominated (F z k) (W z k)) (e : Amount) :
    ∃ (U : Nat → Nat) (r : PublicEvent m), Growing U ∧ Diffuse W d r ∧ restricts d I U r ∧
      Residual.Close (fun z k ↦ e z k + F z (clipped q z k) (p z (clipped q z k)))
        (fun z k ↦ e z k + F z (clipped q z k) (r z (clipped q z k))) := by
  obtain ⟨V,rise,small⟩ := cut pm pq iso (together_common pm pq common)
  exact ⟨V,_,rise,diffuse iso,restricts_rest iso,score dom (small V (fun _ ↦ le_rfl)) e⟩

end Exclusion

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

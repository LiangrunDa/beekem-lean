module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesRadius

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

open Exclusion (Prior)

variable {D : Nat → Prior m q} {U : Nat → Nat}

def tests (pq : PolyBound q) (d : Target.Selectors m q) (D : Nat → Prior m q) (a : Nat) :
    PublicEvent m :=
  fun z k t ↦ HistBooks.tests pq d D a z k t ∨
    let J := Exclusion.scale a
    affordable (radius q J) d J J z k t

theorem tests_common (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q)
    (D : Nat → Prior m q) (a : Nat) : Admission.Common d (tests pq d D a) :=
  Exclusion.common_or pm pq (HistBooks.tests_common pm pq d D a)
    (common pm pq _ _ (budget pq _) d)

def rare (d : Target.Selectors m q) (U : Nat → Nat) (p : PublicEvent m) :=
  ∀ z k t, p z k t →
    let Z := z^(U z)+1
    let i := (d z).2.2.1
    let h := height q z
    ∀ r, payable (q z) h Z r → ¬ possible h Z Z k r i t

theorem conditions {pq : PolyBound q} (no : Exclusion.restricts d (tests pq d D) U p)
    (need : ∀ z k t, p z k t → Attention.eligible d z k t) :
    Exclusion.pointwise d D U p ∧ Prefixes.rare d U p ∧ LayerBooks.rare d U p ∧
      HistBooks.rare d U p ∧ rare d U p := by
  have old : Exclusion.restricts d (HistBooks.tests pq d D) U p := by
    intro z k t yes
    obtain ⟨big,none⟩ := no z k t yes
    exact ⟨big,fun a low seen ↦ none a low (.inl seen)⟩
  obtain ⟨one,two,three,four⟩ := HistBooks.conditions old need
  refine ⟨one,two,three,four,?_⟩
  intro z k t yes
  dsimp only
  intro r pay hit
  exact (no z k t yes).2 (U z) le_rfl (.inr
    (hit.mono le_rfl le_rfl (maximal (J := Exclusion.scale (U z)) pay)))

theorem rare.eventually (no : rare d U p) (rise : Growing U) (E : EditBudget q R)
    (H J : IntervalBudget) :
    ∃ N, ∀ z ≥ N, ∀ k t, p z k t → ¬ affordable R d H J z k t := by
  obtain ⟨n,cap⟩ := Exclusion.superpoly rise E.mask.poly
  obtain ⟨b,colors⟩ := Exclusion.superpoly rise E.colors
  obtain ⟨c,small⟩ := Exclusion.superpoly rise H.poly
  obtain ⟨j,full⟩ := Exclusion.superpoly rise J.poly
  refine ⟨n+b+c+j,fun z hz k t yes ok ↦ ?_⟩
  exact no z k t yes (R z)
    ⟨E.mask.bias z,E.mask.enough z,(cap z (by omega)).le,(colors z (by omega)).le⟩
    (Volumes.possible.mono ok (small z (by omega)).le (full z (by omega)).le le_rfl)

theorem rare.pairs (pq : PolyBound q) (no : rare d U p) (rise : Growing U)
    (E : EditBudget q R) (J : IntervalBudget) (r : Nat) :
    ∃ N, ∀ z ≥ N, ∀ k t, p z k t → Attention.eligible d z k t →
      ¬ narrow (Varying.positive q z) r (J.amount z) k (R z) (d z).2.2.1 t := by
  obtain ⟨n,miss⟩ := no.eventually rise E (band pq r) (adapt pq J)
  exact ⟨n,fun z hz k t yes need low ↦ miss z hz k t yes
    ((low.localCrop need.2.1).possible need.2.1)⟩

theorem rare.threshold (pq : PolyBound q) (no : rare d U p) (rise : Growing U)
    (E : EditBudget q R) :
    ∃ N, ∀ z ≥ N, ∀ k t, p z k t → Attention.eligible d z k t →
      ¬ Histograms.choice (height q z) (height q z) (2^(R z)) k (d z).2.2.1 t := by
  obtain ⟨n,miss⟩ := no.pairs pq rise E (twice E) 0
  refine ⟨n,fun z hz k t yes need hit ↦ ?_⟩
  obtain ⟨c,ok⟩ := Histograms.choice_top.mp hit
  exact miss z hz k t yes need
    (Volumes.narrow_of_sym (Histograms.orbit_symmetric c) need.2.1 ok le_rfl 0)

end VolumeBooks

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

module

public import Proofs.BeeKEM.Security.SelectLevelsHistogramsBooks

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

namespace HistBooks

open Histograms (pool choice fits bill)
open Attention (noEdit)
open Prefixes (onEligible)

variable {d : Target.Selectors m q} {p : PublicEvent m} {z k : Nat}
    {t : Transcript (User (m z))}

def individual (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ J, onEligible d p (affordable d J)

def uniform (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ J, onEligible d p (present d J)

def orbital (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ J : IntervalBudget, onEligible d p fun z k t ↦
    ∃ c : Replay.Mixed.Seed (m z) (q z) (height q z),
      Density.Dense (Histograms.orbit c) (J.amount z) k 0 (d z).2.2.1 t

def moderate (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ H : IntervalBudget, onEligible d p fun z _ t ↦
    ∃ a, bill (Varying.positive q z) a (d z).2.2.1 t ≤ H.amount z

theorem individual.uniform (pq : PolyBound q) (yes : individual d p) : uniform d p := by
  obtain ⟨J,all⟩ := yes
  exact ⟨scale pq J,fun z k pos le t need ↦ afford pq J d need.2.1 (all z k pos le t need)⟩

theorem individual.moderate (yes : individual d p) : moderate d p := by
  obtain ⟨J,all⟩ := yes
  refine ⟨J,fun z k pos le t need ↦ ?_⟩
  obtain ⟨a,_,L,⟨α,inst,ne,F,_,hit⟩,low⟩ := all z k pos le t need
  have live : 0 < L := Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le hit)
  exact ⟨a,le_trans (Nat.le_mul_of_pos_right _ live) low⟩

theorem uniform.orbital (yes : uniform d p) : orbital d p := by
  obtain ⟨J,all⟩ := yes
  exact ⟨J,fun z k pos le t need ↦
    Histograms.choice_top.mp (Histograms.choice_of_pool _ (all z k pos le t need))⟩

theorem orbital.individual (size : moderate d p) (yes : orbital d p) : individual d p := by
  obtain ⟨H,low⟩ := size
  obtain ⟨J,all⟩ := yes
  refine ⟨LayerBooks.combine H J,fun z k pos le t need ↦ ?_⟩
  obtain ⟨a,cost⟩ := low z k pos le t need
  obtain ⟨c,hit⟩ := all z k pos le t need
  exact Histograms.fits_of_bill
    ⟨_,inferInstance,inferInstance,_,(Histograms.orbit_symmetric c).symAt_of a,hit⟩
    (Nat.mul_le_mul_right (J.amount z) cost)

theorem individual_iff (pq : PolyBound q) :
    individual d p ↔ moderate d p ∧ orbital d p :=
  ⟨fun yes ↦ ⟨yes.moderate,(yes.uniform pq).orbital⟩,
    fun yes ↦ yes.2.individual yes.1⟩

theorem uniform_iff (pq : PolyBound q) (size : moderate d p) :
    uniform d p ↔ orbital d p :=
  ⟨uniform.orbital,fun yes ↦ (yes.individual size).uniform pq⟩

theorem uniform.common (pm : PolyBound m) (pq : PolyBound q) (yes : uniform d p) :
    Admission.Common d p := by
  obtain ⟨J,all⟩ := yes
  apply (Admission.common_iff pm pq).mpr
  exact ⟨refs pm pq J,fun z k pos le t need ↦
    (Attention.covered_iff (C := refs pm pq J) (d := d) need.2.1).mp
      (near pm pq J d (all z k pos le t need))⟩

theorem individual.common (pm : PolyBound m) (pq : PolyBound q) (yes : individual d p) :
    Admission.Common d p :=
  (yes.uniform pq).common pm pq

end HistBooks

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

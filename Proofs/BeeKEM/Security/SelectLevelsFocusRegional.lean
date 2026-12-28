module

public import Proofs.BeeKEM.Security.SelectLevelsFocusTracks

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

namespace Attention

open Concentration
open Replay.Mixed (Seed encode)

variable {d : Target.Selectors m q} {W : Law m} {C : References m q} {p r : PublicEvent m}
variable {R U : Nat → Nat} {a b : Nat}

variable {cost : PublicEvent m → Nat → Nat → ℝ≥0∞}

def Regional (bits : Nat → Nat) (d : Target.Selectors m q)
    (cost : PublicEvent m → Nat → Nat → ℝ≥0∞) (p : PublicEvent m) :=
  ∀ a, ∃ r, Admission.Common d r ∧
    AccurateOn bits a (cost (fun z k t ↦ p z k t ∧ ¬ r z k t))

theorem Compares.focus (cmp : Compares q bits W cost)
    (pm : PolyBound m) (pq : PolyBound q) :
    Focus W d p ↔ ∀ r, Isolated bits d cost r →
      SmallOn bits (cost (fun z k t ↦ p z k t ∧ r z k t)) :=
  ⟨fun ok _ yes ↦ cmp.small.mp (ok _ ((cmp.isolated pm pq).mpr yes)),
    fun all _ diffuse ↦ cmp.small.mpr (all _ ((cmp.isolated pm pq).mp diffuse))⟩

theorem Compares.regional (cmp : Compares q bits W cost)
    (pm : PolyBound m) (pq : PolyBound q) :
    Focus W d p ↔ Regional bits d cost p := by
  rw [focus_precise pm pq]
  constructor
  · intro ok a
    obtain ⟨r,common,small⟩ := ok a
    exact ⟨r,common,cmp.down small⟩
  intro ok a
  obtain ⟨r,common,small⟩ := ok (a+1)
  exact ⟨r,common,cmp.up small⟩

theorem Compares.visible_on (cmp : Compares q bits W cost) :
    Focus W d p ↔ Visible bits d (fun r ↦ cost (fun z k t ↦ p z k t ∧ r z k t)) := by
  have eq : Compares q bits (withinEvent W p)
      (fun r ↦ cost (fun z k t ↦ p z k t ∧ r z k t)) :=
    fun r ↦ cmp (fun z k t ↦ p z k t ∧ r z k t)
  exact focus_iff.trans eq.visible.symm

theorem Compares.regional_iff (cmp : Compares q bits W cost)
    (pm : PolyBound m) (pq : PolyBound q) :
    Regional bits d cost p ↔ Visible bits d (fun r ↦ cost (fun z k t ↦ p z k t ∧ r z k t)) :=
  (cmp.regional pm pq).symm.trans cmp.visible_on

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

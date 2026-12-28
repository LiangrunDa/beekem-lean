module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationRate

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

open Registration (active)

def Compares (q bits : Nat → Nat) (W : Law m)
    (cost : PublicEvent m → Nat → Nat → ℝ≥0∞) :=
  ∀ p z k, let limit := active (bits z) (cost p z k)
           limit ≤ mass q W p z k ∧ mass q W p z k ≤ limit + limit

variable {cost : PublicEvent m → Nat → Nat → ℝ≥0∞} {a : Nat}

theorem Compares.down (cmp : Compares q bits W cost) (ok : Accuracy a (mass q W p)) :
    AccurateOn bits a (cost p) :=
  ok.mono fun z k _ ↦ (cmp p z k).1

theorem Compares.up (cmp : Compares q bits W cost) (ok : AccurateOn bits (a+1) (cost p)) :
    Accuracy a (mass q W p) := by
  unfold AccurateOn at ok
  exact (ok.add ok).mono fun z k _ ↦ (cmp p z k).2

theorem Compares.small (cmp : Compares q bits W cost) :
    UniformSmall (mass q W p) ↔ SmallOn bits (cost p) := by
  rw [UniformSmall.iff_accuracy,small_iff_accurate]
  exact ⟨fun ok a ↦ cmp.down (ok a),fun ok a ↦ cmp.up (ok (a+1))⟩

theorem Compares.precise (cmp : Compares q bits W cost) :
    Precise W d ↔ Approximate bits d cost := by
  constructor
  · intro all a
    obtain ⟨p,yes,few⟩ := all a
    exact ⟨p,yes,cmp.down few⟩
  intro all a
  obtain ⟨p,yes,few⟩ := all (a+1)
  exact ⟨p,yes,cmp.up few⟩

theorem Compares.iff_approximate (cmp : Compares q bits W cost)
    (pm : PolyBound m) (pq : PolyBound q) :
    Detectable W d ↔ Approximate bits d cost :=
  (detectable_precise pm pq).trans cmp.precise

def Visible (bits : Nat → Nat) (d : Target.Selectors m q)
    (cost : PublicEvent m → Nat → Nat → ℝ≥0∞) :=
  ∀ p : PublicEvent m, (∀ z k t, p z k t → eligible d z k t) →
    ¬ SmallOn bits (cost p) → ∃ c : Single m q, ¬ SmallOn bits (cost (captured d p c))

theorem Compares.visible (cmp : Compares q bits W cost) :
    Visible bits d cost ↔ Detectable W d := by
  rw [detectable_witness,Visible]
  simp only [cmp.small]

theorem Compares.iff_visible (cmp : Compares q bits W cost)
    (pm : PolyBound m) (pq : PolyBound q) :
    Approximate bits d cost ↔ Visible bits d cost :=
  (cmp.iff_approximate pm pq).symm.trans cmp.visible.symm

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

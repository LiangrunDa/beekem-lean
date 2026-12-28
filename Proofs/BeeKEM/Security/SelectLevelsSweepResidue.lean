module

public import Proofs.BeeKEM.Security.SelectLevelsSweepDisjoint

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

def Isolated (bits : Nat → Nat) (d : Target.Selectors m q)
    (cost : PublicEvent m → Nat → Nat → ℝ≥0∞) (p : PublicEvent m) :=
  (∀ z k t, p z k t → eligible d z k t) ∧
    ∀ r : PublicEvent m, Admission.Common d r →
      SmallOn bits (cost (fun z k t ↦ p z k t ∧ r z k t))

theorem Compares.isolated (cmp : Compares q bits W cost) (pm : PolyBound m) (pq : PolyBound q) :
    Diffuse W d p ↔ Isolated bits d cost p := by
  constructor
  · exact fun ok ↦ ⟨ok.1,fun _ yes ↦ cmp.small.mp (ok.restrict pm pq yes)⟩
  intro ok
  exact (diffuse_iff pm pq ok.1).mpr fun _ yes ↦ cmp.small.mpr (ok.2 _ yes)

theorem Compares.no_isolated (cmp : Compares q bits W cost)
    (pm : PolyBound m) (pq : PolyBound q) :
    Visible bits d cost ↔ ∀ p, Isolated bits d cost p → SmallOn bits (cost p) := by
  rw [cmp.visible]
  exact ⟨fun ok p yes ↦ by
    have diffuse := (cmp.isolated pm pq).mpr yes
    exact cmp.small.mp (ok p diffuse.1 diffuse.2),
    fun all p sub none ↦ cmp.small.mpr (all p ((cmp.isolated pm pq).mp ⟨sub,none⟩))⟩

variable {x : Amount} {F G : (Nat → Nat) → Amount}

theorem SlowClose.congr (ok : SlowClose q x F)
    (same : ∀ R z k, 1 ≤ k → F R z k = G R z k) : SlowClose q x G := by
  obtain ⟨U,rise,close⟩ := ok
  refine ⟨U,rise,fun R grow le ↦ ?_⟩
  have diff := close R grow le
  unfold Residual.Close at diff ⊢
  refine diff.mono fun z k pos ↦ ?_
  simp only [magnitude,same R z _ (clipped_pos q z pos),le_refl]

theorem SlowClose.some (ok : SlowClose q x F) :
    ∃ R, Growing R ∧ Residual.Close x (fun z k ↦ F R z (clipped q z k)) := by
  obtain ⟨U,rise,close⟩ := ok
  exact ⟨U,rise,close U rise (fun _ ↦ le_rfl)⟩

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

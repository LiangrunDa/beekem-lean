module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSumIff

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace Sampling

open Varying (height poly_height)
open Registration
open Attention (Law mass mass_mono Compares)
open RunBook.Repair (expense)

variable (pm : PolyBound m) (pq : PolyBound q) {W : Law m} {d : Target.Selectors m q}
    {p : PublicEvent m}

def intersection (p r : PublicEvent m) : PublicEvent m := fun z k t ↦ p z k t ∧ r z k t

def Scattered (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) :=
  (∀ z k t, p z k t → Reach.event d z k t) ∧
    ∀ (D : Source m q) (R : Nat) (L : Nat → Nat), PolyBound L →
      UniformSmall (mass q W (intersection p (rich D d R L)))

include pm pq in
theorem diffuse (yes : Reach.Diffuse W d p) : Scattered W d p := by
  refine ⟨yes.1,fun D R L pl ↦ ?_⟩
  let M := menu pm pq D d R W pl
  have hit := yes.covered pq M
  have tiny := small pm pq D d R W pl
  refine (hit.add tiny).mono fun z k _ ↦ ?_
  let j := clipped q z k
  rw [mass,(W z j).split _ (M.covers d z j)]
  exact add_le_add ((W z j).mono (fun _ h ↦ ⟨h.1.1,h.2⟩))
    ((W z j).mono fun _ h ↦ ⟨⟨h.1.2.1,h.2⟩,h.1.2⟩)

include pq in
theorem scatter (yes : Scattered W d p) : Reach.Diffuse W d p := by
  refine ⟨yes.1,fun c ↦ ?_⟩
  let B := c.menu
  rw [c.eq_covered]
  refine (yes.2 (sample pq B) 0 B.size B.poly).mono (mass_mono ?_)
  intro z k _ _ t mem
  have eligible := yes.1 z k t mem.1
  refine ⟨mem.1,eligible,le_of_not_gt fun bad ↦ ?_⟩
  exact (sample_sub pq d B z k t ⟨eligible,bad⟩).2 mem.2

include pm pq in
theorem scattered_iff : Reach.Diffuse W d p ↔ Scattered W d p :=
  ⟨diffuse pm pq,scatter pq⟩

include pm pq in
theorem isolated_iff {cost : PublicEvent m → Nat → Nat → ℝ≥0∞}
    (cmp : Compares q bits W cost) : Reach.Isolated bits d cost p ↔ Scattered W d p :=
  (Reach.isolated_iff cmp pq).trans (scattered_iff pm pq)

include pm pq in
theorem visible_iff {cost : PublicEvent m → Nat → Nat → ℝ≥0∞}
    (cmp : Compares q bits W cost) : Reach.Visible bits d cost ↔ Adequate W d :=
  (Reach.visible_iff cmp).trans (detectable_iff pm pq W d)

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

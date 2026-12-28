module

public import Proofs.BeeKEM.Security.PhaseLearningTeachPlan
public import Proofs.BeeKEM.Security.NeighborhoodNearest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature throughRow)
open Pack.Feature (Cell)
open Pack.Keyed (Policy)
open HeldOut (Trace)

variable {P : Suite} {m q B W h t w k D : Nat}

open Neighborhood (merge)

def Below (R M : Mask m q) : Prop :=
  (∀ u, R.initial u = true → M.initial u = true) ∧
    ∀ s, R.row s = true → M.row s = true

variable {v : Trace m} {M : Mask m q} {D : Fin t → Mask m q}

theorem merged (must : Below (least q v) M) (small : ∀ j, Below (D j) M)
    (leaf : ∀ u, M.initial u = true → ∃ j, (D j).initial u = true)
    (row : ∀ s, M.row s = true → ∃ j, (D j).row s = true)
    (pair : ∀ j, ValidMask (Common.all m) k v (merge (least q v) (D j))) :
    ValidMask (Common.all m) k v M := by
  have lift (j) : Below (merge (least q v) (D j)) M := by
    constructor
    · exact fun u h ↦ (Bool.or_eq_true_iff.mp h).elim (must.1 u) ((small j).1 u)
    · exact fun s h ↦ (Bool.or_eq_true_iff.mp h).elim (must.2 s) ((small j).2 s)
  refine ⟨fun s need ↦ must.2 s (active need),?_,?_⟩
  · intro s on
    obtain ⟨j,yes⟩ := row s on
    have dep := (pair j).2.1 s (Bool.or_eq_true_iff.mpr (Or.inr yes))
    exact ⟨fun u edge ↦ (lift j).1 u (dep.1 u edge),
      fun a edge ↦ (lift j).2 a (dep.2 a edge)⟩
  intro x view leak
  constructor
  · intro mark
    obtain ⟨j,yes⟩ := leaf x mark
    exact ((pair j).2.2 x view leak).1 (Bool.or_eq_true_iff.mpr (Or.inr yes))
  · intro s mark
    obtain ⟨j,yes⟩ := row s mark
    exact ((pair j).2.2 x view leak).2 s (Bool.or_eq_true_iff.mpr (Or.inr yes))

namespace Plan

variable (C : Plan m q B W) (v u : Trace m) (i : Fin B)

def project : Mask m q where
  initial a := C.mark u i (.inl a)
  row s := C.mark u i (C.field.row v s)

def Compatible (pool : Set (Trace m)) (k : Nat) : Prop :=
  ∀ u ∈ pool, ValidMask (Common.all m) k v (merge (least q v) (C.project v u i))

variable {C v i} {pool : Set (Trace m)} {Y : Fin t → Trace m}

theorem Compatible.fit (ok : C.Compatible v i pool k) (clean : ∀ j, Y j ∈ pool)
    (must : Below (least q v) (C.picked v Y i)) :
    ValidMask (Common.all m) k v (C.picked v Y i) := by
  apply merged (D := fun j ↦ C.project v (Y j) i) must
  · intro j
    exact ⟨fun a h ↦ (C.picked_initial v Y i a).mpr ⟨j,h⟩,
      fun s h ↦ (C.picked_row v Y i s).mpr ⟨j,h⟩⟩
  · exact fun a ↦ (C.picked_initial v Y i a).mp
  · exact fun s ↦ (C.picked_row v Y i s).mp
  exact fun j ↦ ok (Y j) (clean j)

end Plan

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach

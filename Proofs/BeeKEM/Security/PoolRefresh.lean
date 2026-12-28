module

public import Proofs.BeeKEM.Security.FiniteRefresh

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Pool

open MeasureTheory

theorem regroup {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (a : Measure A) (b : Measure B)
    (c : Measure C) (d : Measure D) [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun t : (A × B) × C × D ↦ ((t.1.1, t.2.1), t.1.2, t.2.2))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have swap : MeasurePreserving (fun t : (A × B) × C ↦ ((t.1.1, t.2), t.1.2))
      ((a.prod b).prod c) ((a.prod c).prod b) :=
    ((measurePreserving_prodAssoc a c b).symm _).comp
      (((MeasurePreserving.id a).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc a b c))
  exact (measurePreserving_prodAssoc (a.prod c) b d).comp
    ((swap.prod (MeasurePreserving.id d)).comp
      ((measurePreserving_prodAssoc (a.prod b) c d).symm _))

variable {X : Type} {d N : Nat}

theorem read_preserving {I J : Type} [Fintype I] [Fintype J] [MeasurableSpace X]
    (e : I ↪ J) (ν : Measure X) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun x : J → X ↦ fun i ↦ x (e i)) (Measure.pi fun _ : J ↦ ν)
      (Measure.pi fun _ : I ↦ ν) := by
  classical
  let p := fun j : J ↦ j ∈ Set.range e
  let : Fintype (Subtype p) := Subtype.fintype p
  let f : I ≃ Subtype p := Equiv.ofInjective e e.injective
  have split := measurePreserving_piEquivPiSubtypeProd (fun _ : J ↦ ν) p
  have relabel := (measurePreserving_piCongrLeft (fun _ : Subtype p ↦ ν) f).symm _
  exact relabel.comp (measurePreserving_fst.comp split)

def replaceHead (_le : d ≤ N) (t : (Fin N → X) × (Fin d → X)) (i : Fin N) :=
  if h : i.val < d then t.2 ⟨i.val, h⟩ else t.1 i

theorem replaceHead_preserving [MeasurableSpace X] (le : d ≤ N) (ν : Measure X)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (replaceHead (X := X) le)
      ((Measure.pi fun _ : Fin N ↦ ν).prod (Measure.pi fun _ : Fin d ↦ ν))
      (Measure.pi fun _ : Fin N ↦ ν) := by
  let p := fun i : Fin N ↦ i.val < d
  let head : Subtype p ↪ Fin d :=
    ⟨fun i ↦ ⟨i.val.val, i.property⟩, fun _ _ e ↦ Subtype.ext (Fin.ext (congrArg (Fin.val (n := d)) e))⟩
  let tail : {i // ¬p i} ↪ Fin N := ⟨Subtype.val, Subtype.val_injective⟩
  have join := (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ ν) p).symm _
  have eq : replaceHead (X := X) le =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ X) p).symm ∘
        (Prod.map (fun x : Fin d → X ↦ fun i ↦ x (head i))
          (fun x : Fin N → X ↦ fun i ↦ x (tail i)) ∘ Prod.swap) := by
    funext t
    apply (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ X) p).injective
    rw [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
    apply Prod.ext
    · funext i
      exact dite_eq_left i.property
    · funext i
      exact dite_eq_right i.property
  rw [eq]
  exact join.comp (((read_preserving head ν).prod (read_preserving tail ν)).comp
    Measure.measurePreserving_swap)

end Proofs.BeeKEM.Security.Batch.Pool

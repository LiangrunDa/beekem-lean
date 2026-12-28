module

public import Proofs.BeeKEM.Security.PathProjection
public import Proofs.BeeKEM.Security.JointCorrect

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path

open MeasureTheory OneSession.Joint
open scoped ENNReal

variable {P : Suite} {W : Type} {h r : Nat} {width : Fin h → Nat}

def pick (i : Fin r) (a : Layer P r) : Layer P 1 :=
  ((a.1.1, fun _ ↦ a.1.2 i), fun _ ↦ a.2 i)

def trial (x : Input P W width) (j : Fin h) (i : Fin (width j)) : Trial P :=
  ⟨P.share ((x.2 j).1.2 i) (x.2 j).1.1.2, (above x.1.1.2 x.2 j).2, (x.2 j).2 i⟩

def failure (j : Fin h) (i : Fin (width j)) : Set (Input P W width) :=
  {x | ¬ (trial x j i).ok}

theorem above_update (root : Pair P) (x : Layers P width) (j : Fin h)
    (a : Layer P (width j)) :
    above root (Function.update x j a) j = above root x j := by
  unfold above
  split
  · rename_i hj
    have ne : (⟨j.val + 1, hj⟩ : Fin h) ≠ j := by
      intro e
      exact Nat.succ_ne_self _ (congrArg Fin.val e)
    rw [Function.update_of_ne ne]
  · rfl

theorem refresh_failure (j : Fin h) (i : Fin (width j)) (x : Input P W width)
    (a : Layer P (width j)) :
    FiniteRefresh.refresh (X := fun l ↦ Layer P (width l)) j (x, a) ∈ failure j i ↔
      actual (pick i a) ∈ badInputs P (above x.1.1.2 x.2 j).2 := by
  simp only [FiniteRefresh.refresh, failure, Set.mem_ofPred_eq, trial, above_update,
    Function.update_self]
  rfl

namespace Sources

theorem marginal {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (i : Fin r) : MeasurePreserving (fun x : Fin r → X ↦ fun _ : Fin 1 ↦ x i)
      (Measure.pi fun _ : Fin r ↦ μ) (Measure.pi fun _ : Fin 1 ↦ μ) :=
  ((measurePreserving_funUnique μ (Fin 1)).symm _).comp
    (measurePreserving_eval (fun _ : Fin r ↦ μ) i)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P W)

theorem pick_preserving (i : Fin r) :
    MeasurePreserving (pick (P := P) i) (S.layer r) (wrapLaw (P := P) S.pairs S.coins) :=
  ((MeasurePreserving.id S.pairs).prod (marginal (S.pairs.map Prod.fst) i)).prod
    (marginal S.coins i)

theorem focus_preserving (width : Fin h → Nat) (i : Fin h) :
    MeasurePreserving (fun x : Input P W width ↦ (x.2 i).1.1) (S.inputs width) S.pairs := by
  have path : MeasurePreserving Prod.snd (S.inputs width)
      (Measure.pi fun j ↦ S.layer (width j)) := measurePreserving_snd
  have layer := (measurePreserving_eval (fun j ↦ S.layer (width j)) i).comp path
  have a : MeasurePreserving Prod.fst (S.layer (width i))
      (S.pairs.prod (Measure.pi fun _ : Fin (width i) ↦ S.pairs.map Prod.fst)) :=
    measurePreserving_fst
  exact measurePreserving_fst.comp (a.comp layer)

theorem root_preserving (width : Fin h → Nat) :
    MeasurePreserving (fun x : Input P W width ↦ x.1.1) (S.inputs width) S.root := by
  have left : MeasurePreserving Prod.fst (S.inputs width) (S.root.prod S.side) := measurePreserving_fst
  exact measurePreserving_fst.comp left

end Sources
end Proofs.BeeKEM.Security.Batch.Path

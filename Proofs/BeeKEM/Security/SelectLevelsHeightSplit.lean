module

public import Proofs.BeeKEM.Security.SelectLevelsHeightView

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Height

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

noncomputable def lightLaw (m q h : Nat) : Measure (Light P m q h) :=
  (S.pairs.map Prod.fst).prod (extrasLaw S m q h)

instance (m q h : Nat) : IsProbabilityMeasure (lightLaw S m q h) := by
  unfold lightLaw
  infer_instance

theorem split_names (m q h : Nat) :
    MeasurePreserving (fun x : Names P m q (h+1) ↦
      (x ∘ embed, fun i : Slot q ↦ x (focus i (Fin.last h))))
      (namesLaw S m q (h+1))
      ((namesLaw S m q h).prod (Measure.pi fun _ : Slot q ↦ S.pairs)) := by
  let f : Address m q h ⊕ Slot q ↪ Address m q (h+1) := ⟨includeRoot,includeRoot_injective⟩
  exact (measurePreserving_sumPiEquivProdPi
    (X := fun _ : Address m q h ⊕ Slot q ↦ Batch.Pair P) (fun _ ↦ S.pairs)).comp
      (Batch.Pool.read_preserving f S.pairs)

theorem extras (tab : Table P m q (h+1)) (j : Slot q) :
    MeasurePreserving (fun a : Extras P m q (h+1) ↦ fun l : Fin h ↦
      ((a l.castSucc).1 ∘ ordinal m q h,(a l.castSucc).2 ∘ route j tab))
      (extrasLaw S m q (h+1)) (extrasLaw S m q h) := by
  let ν := Batch.Pool.extras (P := P) S.keys S.coins (count m q (h+1))
  let μ := Batch.Pool.extras (P := P) S.keys S.coins (count m q h)
  have mp := (Batch.Pool.read_preserving (ordinal m q h) S.keys).prod
    (Batch.Pool.read_preserving (route j tab) S.coins)
  let e : Fin h ↪ Fin (h+1) := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  exact (measurePreserving_pi (fun _ : Fin h ↦ ν) (fun _ ↦ μ)
    (f := fun _ ↦ Prod.map (fun z ↦ z ∘ ordinal m q h) (fun z ↦ z ∘ route j tab))
    (fun _ ↦ mp)).comp (Batch.Pool.read_preserving e ν)

include independent

theorem reduceRow_law (tab : Table P m q (h+1)) (j : Slot q) :
    MeasurePreserving (reduceRow tab j) (rowLaw S m q (h+1)) (lightLaw S m q h) := by
  unfold rowLaw
  rw [independent]
  exact measurePreserving_fst.prod (extras S tab j)

theorem insert_root (m q h : Nat) :
    MeasurePreserving (fun a : Batch.Pair P × Light P m q h ↦ ((a.2.1,a.1),a.2.2))
      (S.pairs.prod (lightLaw S m q h)) (rowLaw S m q h) := by
  unfold rowLaw lightLaw
  rw [independent]
  exact (Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp
    ((measurePreserving_prodAssoc S.pairs (S.pairs.map Prod.fst) (extrasLaw S m q h)).symm _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Height

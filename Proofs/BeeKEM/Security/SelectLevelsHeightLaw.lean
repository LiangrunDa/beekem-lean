module

public import Proofs.BeeKEM.Security.SelectLevelsHeightSplit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Height

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

noncomputable def lightRows (m q h : Nat) : Measure (Slot q → Light P m q h) :=
  Measure.pi fun _ ↦ lightLaw S m q h

instance (m q h : Nat) : IsProbabilityMeasure (lightRows S m q h) := by
  unfold lightRows
  infer_instance

include independent

theorem reduce_all (tab : Table P m q (h+1)) :
    MeasurePreserving (fun r : Rows P m q (h+1) ↦ fun i ↦ reduceRow tab i (r i))
      (rowsLaw S m q (h+1)) (lightRows S m q h) :=
  measurePreserving_pi (fun _ : Slot q ↦ rowLaw S m q (h+1)) (fun _ ↦ lightLaw S m q h)
    (f := reduceRow tab) (reduceRow_law S independent tab)

theorem combine (m q h : Nat) :
    MeasurePreserving (fun x : (Slot q → Batch.Pair P) × (Slot q → Light P m q h) ↦
      fun i ↦ (((x.2 i).1,x.1 i),(x.2 i).2))
      ((Measure.pi fun _ : Slot q ↦ S.pairs).prod (lightRows S m q h)) (rowsLaw S m q h) := by
  have join := (measurePreserving_arrowProdEquivProdArrow (Batch.Pair P)
    (Light P m q h) (Slot q) (fun _ ↦ S.pairs) (fun _ ↦ lightLaw S m q h)).symm _
  exact (measurePreserving_pi (fun _ : Slot q ↦ S.pairs.prod (lightLaw S m q h))
    (fun _ ↦ rowLaw S m q h) (f := fun _ x ↦ ((x.2.1,x.1),x.2.2))
    (fun _ ↦ insert_root S independent m q h)).comp join

variable [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem strip (m q h : Nat) :
    MeasurePreserving (fun x : Draw P m q (h+1) ↦ (x.1,fun i ↦ reduceRow (table x) i (x.2 i)))
      (draws S m q (h+1)) ((namesLaw S m q (h+1)).prod (lightRows S m q h)) := by
  let pub := fun x : Names P m q (h+1) ↦ fun a ↦ (x a).1
  have tab : Measurable pub :=
    measurable_pi_iff.mpr fun a ↦ measurable_fst.comp (measurable_pi_apply a)
  have ev : Measurable (fun x : Table P m q (h+1) × Rows P m q (h+1) ↦
      fun i ↦ reduceRow x.1 i (x.2 i)) :=
    measurable_from_prod_countable_right fun t ↦ (reduce_all S independent t).measurable
  exact (MeasurePreserving.id (namesLaw S m q (h+1))).skew_product
    (g := fun x (r : Rows P m q (h+1)) i ↦ reduceRow (pub x) i (r i)) (ev.comp (tab.prodMap measurable_id))
    (ae_of_all _ fun x ↦ (reduce_all S independent (pub x)).map_eq)

theorem preserving (m q h : Nat) :
    MeasurePreserving project (draws S m q (h+1)) (draws S m q h) := by
  let split := (split_names S m q h).prod (MeasurePreserving.id (lightRows S m q h))
  let regroup := measurePreserving_prodAssoc (namesLaw S m q h)
    (Measure.pi fun _ : Slot q ↦ S.pairs) (lightRows S m q h)
  exact ((MeasurePreserving.id _).prod (combine S independent m q h)).comp
    (regroup.comp (split.comp (strip S independent m q h)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Height

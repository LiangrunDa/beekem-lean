module

public import Proofs.BeeKEM.Security.SelectLevelsPaddingView

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Padding

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {Q : Nat} (le : q ≤ Q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

theorem extras (tab : Table P m Q h) (j : Slot q) :
    MeasurePreserving (fun a : Extras P m Q h ↦ fun l : Fin h ↦
      ((a l).1 ∘ ordinal le m h,(a l).2 ∘ route le j tab))
      (extrasLaw S m Q h) (extrasLaw S m q h) := by
  let ν := Batch.Pool.extras (P := P) S.keys S.coins (count m Q h)
  let μ := Batch.Pool.extras (P := P) S.keys S.coins (count m q h)
  have mp := (Batch.Pool.read_preserving (ordinal le m h) S.keys).prod
    (Batch.Pool.read_preserving (route le j tab) S.coins)
  exact measurePreserving_pi (fun _ : Fin h ↦ ν) (fun _ ↦ μ)
    (f := fun _ ↦ Prod.map (fun z ↦ z ∘ ordinal le m h) (fun z ↦ z ∘ route le j tab))
    (fun _ ↦ mp)

theorem reduce_all (tab : Table P m Q h) :
    MeasurePreserving (fun r : Rows P m Q h ↦ fun i ↦ reduceRow le tab i (r (Collect.slot le i)))
      (rowsLaw S m Q h) (rowsLaw S m q h) :=
  (measurePreserving_pi (fun _ : Slot q ↦ rowLaw S m Q h) (fun _ ↦ rowLaw S m q h)
    (f := reduceRow le tab) (fun j ↦ (MeasurePreserving.id S.root).prod
      (extras le S tab j))).comp (Batch.Pool.read_preserving (Collect.slot le) (rowLaw S m Q h))

variable [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem strip (m h : Nat) :
    MeasurePreserving (fun x : Draw P m Q h ↦ (x.1,fun i ↦
      reduceRow le (table x) i (x.2 (Collect.slot le i))))
      (draws S m Q h) ((namesLaw S m Q h).prod (rowsLaw S m q h)) := by
  let pub := fun x : Names P m Q h ↦ fun a ↦ (x a).1
  have tab : Measurable pub :=
    measurable_pi_iff.mpr fun a ↦ measurable_fst.comp (measurable_pi_apply a)
  have ev : Measurable (fun x : Table P m Q h × Rows P m Q h ↦
      fun i ↦ reduceRow le x.1 i (x.2 (Collect.slot le i))) :=
    measurable_from_prod_countable_right fun t ↦ (reduce_all le S t).measurable
  exact (MeasurePreserving.id (namesLaw S m Q h)).skew_product
    (g := fun x (r : Rows P m Q h) i ↦ reduceRow le (pub x) i (r (Collect.slot le i)))
    (ev.comp (tab.prodMap measurable_id))
    (ae_of_all _ fun x ↦ (reduce_all le S (pub x)).map_eq)

theorem preserving (m h : Nat) :
    MeasurePreserving (project le) (draws S m Q h) (draws S m q h) := by
  let f : Address m q h ↪ Address m Q h := ⟨embed le,embed_injective le⟩
  exact ((Batch.Pool.read_preserving f S.pairs).prod (MeasurePreserving.id (rowsLaw S m q h))).comp
    (strip le S m h)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Padding

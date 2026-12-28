module

public import Proofs.BeeKEM.Security.WideDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

noncomputable def namesLaw (m q h : Nat) : Measure (Names P m q h) :=
  Measure.pi fun _ ↦ S.pairs

noncomputable def extrasLaw (m q h : Nat) : Measure (Extras P m q h) :=
  Measure.pi fun _ ↦ Batch.Pool.extras (P := P) S.keys S.coins (count m q h)

instance (m q h : Nat) : IsProbabilityMeasure (namesLaw S m q h) :=
  by unfold namesLaw; infer_instance

instance (m q h : Nat) : IsProbabilityMeasure (extrasLaw S m q h) :=
  by unfold extrasLaw; infer_instance

noncomputable def rowLaw (m q h : Nat) : Measure (Row P m q h) :=
  S.root.prod (extrasLaw S m q h)

instance (m q h : Nat) : IsProbabilityMeasure (rowLaw S m q h) :=
  by unfold rowLaw; infer_instance

noncomputable def rowsLaw (m q h : Nat) : Measure (Rows P m q h) :=
  Measure.pi fun _ ↦ rowLaw S m q h

instance (m q h : Nat) : IsProbabilityMeasure (rowsLaw S m q h) :=
  by unfold rowsLaw; infer_instance

noncomputable def draws (m q h : Nat) : Measure (Draw P m q h) :=
  (namesLaw S m q h).prod (rowsLaw S m q h)

instance (m q h : Nat) : IsProbabilityMeasure (draws S m q h) :=
  by unfold draws; infer_instance

noncomputable abbrev sideLaw (n m q h : Nat) : Measure (Side P n m q h) :=
  Position.finiteLaw (draws S m q h) (uniform n) (q+1)

noncomputable def source (n m q h : Nat) : Sources P (Side P n m q h) where
  root := S.root
  side := sideLaw S n m q h
  pairs := S.pairs
  keys := S.keys
  coins := S.coins
  root_prob := inferInstance
  side_prob := inferInstance
  pairs_prob := inferInstance
  keys_prob := inferInstance
  coins_prob := inferInstance

theorem name_preserving (a : Address m q h) :
    MeasurePreserving (fun x : Draw P m q h ↦ x.1 a) (draws S m q h) S.pairs :=
  (measurePreserving_eval (fun _ : Address m q h ↦ S.pairs) a).comp
    (show MeasurePreserving Prod.fst (draws S m q h) (namesLaw S m q h) from measurePreserving_fst)

theorem row_preserving (m h : Nat) (i : Slot q) :
    MeasurePreserving (fun x : Draw P m q h ↦ x.2 i) (draws S m q h) (rowLaw S m q h) :=
  (measurePreserving_eval (fun _ : Slot q ↦ rowLaw S m q h) i).comp
    (show MeasurePreserving Prod.snd (draws S m q h) (rowsLaw S m q h) from measurePreserving_snd)

theorem valid (m q h : Nat) {K : Keys P} (v : Two.Consistent S K) :
    ∀ᵐ x ∂draws S m q h, Valid K x := by
  apply Filter.Eventually.and
  · exact ae_all_iff.mpr fun j ↦ (name_preserving S j).quasiMeasurePreserving.ae v.pair
  · have top : MeasurePreserving Prod.fst (rowLaw S m q h) S.root := measurePreserving_fst
    exact ae_all_iff.mpr fun i ↦ (top.comp (row_preserving S m h i)).quasiMeasurePreserving.ae v.root

end Proofs.BeeKEM.Security.Live.Wide

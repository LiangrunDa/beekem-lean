module

public import Proofs.BeeKEM.Security.RepeatedDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

noncomputable def tableLaw (q : Nat) : Measure (Table P q) :=
  Measure.pi fun _ ↦ S.pairs

noncomputable def rowLaw (i : Slot q) : Measure (Row P i) :=
  S.root.prod ((Measure.pi fun _ : Earlier i ↦ S.coins).prod (S.layer 1))

noncomputable def rowsLaw (q : Nat) : Measure (Rows P q) :=
  Measure.pi (rowLaw S)

instance (q : Nat) : IsProbabilityMeasure (tableLaw S q) := by unfold tableLaw; infer_instance

instance (i : Slot q) : IsProbabilityMeasure (rowLaw S i) := by unfold rowLaw; infer_instance

instance (q : Nat) : IsProbabilityMeasure (rowsLaw S q) := by unfold rowsLaw; infer_instance

noncomputable def bookLaw (q : Nat) : Measure (Book P q) :=
  (tableLaw S q).prod (rowsLaw S q)

instance (q : Nat) : IsProbabilityMeasure (bookLaw S q) := by unfold bookLaw; infer_instance

noncomputable def draws (q : Nat) : Measure (Draw P q) :=
  (bookLaw S q).prod (bookLaw S q)

instance (q : Nat) : IsProbabilityMeasure (draws S q) := by unfold draws; infer_instance

noncomputable def source (q : Nat) : Sources P (Draw P q) where
  root := S.root
  side := draws S q
  pairs := S.pairs
  keys := S.keys
  coins := S.coins
  root_prob := inferInstance
  side_prob := inferInstance
  pairs_prob := inferInstance
  keys_prob := inferInstance
  coins_prob := inferInstance

theorem book_preserving (u : Bool) :
    MeasurePreserving (fun x ↦ book x u) (draws S q) (bookLaw S q) := by
  cases u
  · exact measurePreserving_fst
  · exact measurePreserving_snd

theorem entry_preserving (j : Entry q) :
    MeasurePreserving (fun b : Book P q ↦ b.1 j) (bookLaw S q) S.pairs := by
  have keys : MeasurePreserving Prod.fst (bookLaw S q) (tableLaw S q) := measurePreserving_fst
  exact (measurePreserving_eval (fun _ : Entry q ↦ S.pairs) j).comp keys

theorem row_preserving (i : Slot q) :
    MeasurePreserving (fun b : Book P q ↦ b.2 i) (bookLaw S q) (rowLaw S i) := by
  have rows : MeasurePreserving Prod.snd (bookLaw S q) (rowsLaw S q) := measurePreserving_snd
  exact (measurePreserving_eval (rowLaw S) i).comp rows

theorem root_preserving (i : Slot q) :
    MeasurePreserving (fun b : Book P q ↦ (b.2 i).1) (bookLaw S q) S.root := by
  have a : MeasurePreserving Prod.fst (rowLaw S i) S.root := measurePreserving_fst
  exact a.comp (row_preserving S i)

theorem layer_preserving (i : Slot q) :
    MeasurePreserving (fun b : Book P q ↦ (b.2 i).2.2) (bookLaw S q) (S.layer 1) := by
  have a : MeasurePreserving Prod.snd (rowLaw S i)
      ((Measure.pi fun _ : Earlier i ↦ S.coins).prod (S.layer 1)) := measurePreserving_snd
  exact measurePreserving_snd.comp (a.comp (row_preserving S i))

theorem upper_preserving (i : Slot q) :
    MeasurePreserving (fun b : Book P q ↦ (b.2 i).2.2.1.1) (bookLaw S q) S.pairs := by
  have a : MeasurePreserving Prod.fst (S.layer 1)
      (S.pairs.prod (Measure.pi fun _ : Fin 1 ↦ S.pairs.map Prod.fst)) := measurePreserving_fst
  exact measurePreserving_fst.comp (a.comp (layer_preserving S i))

variable {K : Keys P}

theorem valid_book (q : Nat) (v : Two.Consistent S K) :
    ∀ᵐ b ∂bookLaw S q, ValidBook K b := by
  apply Filter.Eventually.and
  · exact ae_all_iff.mpr fun j ↦ (entry_preserving S j).quasiMeasurePreserving.ae v.pair
  · exact ae_all_iff.mpr fun i ↦ ((root_preserving S i).quasiMeasurePreserving.ae v.root).and
      ((upper_preserving S i).quasiMeasurePreserving.ae v.pair)

theorem valid (q : Nat) (v : Two.Consistent S K) : ∀ᵐ x ∂draws S q, Valid K x :=
  ae_all_iff.mpr fun u ↦ (book_preserving S u).quasiMeasurePreserving.ae (valid_book S q v)

end Proofs.BeeKEM.Security.Live.Repeated

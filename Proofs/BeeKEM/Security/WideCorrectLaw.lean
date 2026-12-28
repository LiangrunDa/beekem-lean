module

public import Proofs.BeeKEM.Security.WideCorrectDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Correct

open MeasureTheory Batch.Path
open scoped ENNReal

variable {P : Suite} {m q h : Nat}
  [MeasurableSpace P.PK] [MeasurableSpace P.SK]
  [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

def promote (a : Batch.Pair P) : Batch.Root.Origin P := (a.1, a)

omit [MeasurableSpace P.DK] [MeasurableSpace P.Coins] in
theorem promote_measurable : Measurable (promote (P := P)) := measurable_fst.prodMk measurable_id

noncomputable def parentLaw (l : Fin h) : Measure (Batch.Root.Origin P) :=
  if l.val + 1 < h then S.pairs.map promote else S.root

instance (l : Fin h) : IsProbabilityMeasure (parentLaw S l) := by
  unfold parentLaw
  split
  · exact (Measure.isProbabilityMeasure_map_iff promote_measurable.aemeasurable).mpr inferInstance
  · infer_instance

theorem below_top (i : Slot q) (l : Fin h) {a : Address m q h}
    (ha : old i a) (lt : l.val + 1 < h) :
    MeasurePreserving (drawFor (P := P) i l a) (draws S m q h)
      (Batch.Root.inputs (parentLaw S l) S.pairs S.coins 1) := by
  let b := S.pairs.prod (Measure.pi fun _ : Fin 1 ↦ S.pairs.map Prod.fst)
  let c := Measure.pi fun _ : Fin 1 ↦ S.coins
  let r := S.pairs.map promote
  have parent : MeasurePreserving promote S.pairs r := ⟨promote_measurable, rfl⟩
  have keys := (parent.prod (pair_preserving S)).comp
    (extract_three S.pairs _ _ _ (focus_next i l lt)
      (focus_ne ha ⟨l.val + 1, lt⟩) (focus_ne ha l))
  have row := measurePreserving_eval (fun _ : Slot q ↦ rowLaw S m q h) i
  have coins := (coin_preserving S l a).comp (measurePreserving_snd.comp row)
  have actual := (measurePreserving_prodAssoc r b c).comp (keys.prod coins)
  rw [parentLaw, ite_eq_left lt]
  unfold drawFor message
  simp only [dite_eq_left lt]
  exact actual

theorem top (i : Slot q) (l : Fin h) {a : Address m q h} (ha : old i a)
    (last : ¬ l.val + 1 < h) :
    MeasurePreserving (drawFor (P := P) i l a) (draws S m q h)
      (Batch.Root.inputs (parentLaw S l) S.pairs S.coins 1) := by
  let b := S.pairs.prod (Measure.pi fun _ : Fin 1 ↦ S.pairs.map Prod.fst)
  let c := Measure.pi fun _ : Fin 1 ↦ S.coins
  have keys := (pair_preserving S).comp
    (extract_two S.pairs (focus i l) a (focus_ne ha l))
  have row := measurePreserving_eval (fun _ : Slot q ↦ rowLaw S m q h) i
  have rest := ((MeasurePreserving.id S.root).prod (coin_preserving S l a)).comp row
  have reorder := (measurePreserving_prodAssoc S.root b c).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id c)).comp
      ((measurePreserving_prodAssoc b S.root c).symm _))
  have actual := reorder.comp (keys.prod rest)
  rw [parentLaw, ite_eq_right last]
  unfold drawFor message
  simp only [dite_eq_right last]
  exact actual

theorem draw_preserving (i : Slot q) (l : Fin h) {a : Address m q h} (ha : old i a) :
    MeasurePreserving (drawFor (P := P) i l a) (draws S m q h)
      (Batch.Root.inputs (parentLaw S l) S.pairs S.coins 1) := by
  by_cases lt : l.val + 1 < h
  · exact below_top S i l ha lt
  · exact top S i l ha lt

variable {S} [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {ε : ℝ≥0∞}

theorem check_le (fixed : FixedMessageCorrect P
    (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (i : Slot q) (l : Fin h) (a : Address m q h) :
    draws S m q h {x | old i a ∧ ¬ (check x i l a).ok} ≤ ε := by
  by_cases ha : old i a
  · have eq : {x : Draw P m q h | old i a ∧ ¬ (check x i l a).ok} =
        drawFor i l a ⁻¹' OneSession.Joint.badDraw P := by
      ext x
      exact and_iff_right ha
    rw [eq, (draw_preserving S i l ha).measure_preimage
      (Set.to_countable _).measurableSet.nullMeasurableSet]
    exact OneSession.Joint.badDraw_le fixed
  · simp [ha]

theorem bad_le (fixed : FixedMessageCorrect P
    (OneSession.Joint.actualLaw S.pairs S.coins) ε) (m q h : Nat) :
    draws S m q h {x | ¬ Good x} ≤ (((q+1) * h * count m q h : Nat) : ℝ≥0∞) * ε := by
  let T := Slot q × Fin h × Address m q h
  let bad (t : T) := {x : Draw P m q h | old t.1 t.2.2 ∧ ¬ (check x t.1 t.2.1 t.2.2).ok}
  have eq : {x : Draw P m q h | ¬ Good x} = ⋃ t, bad t := by
    ext x
    simp only [Good, Set.mem_ofPred_eq, not_forall, exists_prop, Set.mem_iUnion, T, Prod.exists, bad]
  have size : Fintype.card T = (q+1) * h * count m q h := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_congr (code m q h)]
    simp [Slot, Index, Nat.mul_assoc]
  rw [eq]
  apply (measure_iUnion_fintype_le _ _).trans
  calc
    _ ≤ ∑ _t : T, ε := Finset.sum_le_sum fun t _ ↦ check_le fixed t.1 t.2.1 t.2.2
    _ = _ := by simp [nsmul_eq_mul, size]

end Proofs.BeeKEM.Security.Live.Wide.Correct

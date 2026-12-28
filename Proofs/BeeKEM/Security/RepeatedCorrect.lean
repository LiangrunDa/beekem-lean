module

public import Proofs.BeeKEM.Security.RepeatedChecks

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

theorem total (q : Nat) :
    (∑ i : Fin q, ∑ _ : Bool, (i.val + 2)) = q * (q+3) := by
  simp only [Fintype.sum_bool]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ j + 2 + (j+2))]
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, ih]; ring

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {S : Sources P Unit} {K : Keys P} {e : P.SK ↪ Bits n} {ε : ℝ≥0∞}
    {A : Game.Player Bool (Pair.Response P n)} {k : Nat}

theorem bad_at (v : Two.Consistent S K)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (i : Slot q) (u : Bool) :
    draws S q {x | ¬ GoodAt x u i} ≤ ((i.val+2 : Nat) : ℝ≥0∞) * ε := by
  have le := (source S q).unreliable_le (width i) fixed
  have size : (∑ j, width i j) = i.val+2 := by simp [width, Fin.sum_univ_two]
  rw [size] at le
  rw [← (overlay_preserving S u i v).measure_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  refine le_trans (measure_mono ?_) le
  exact fun _ h ok ↦ h (good_at K u ok)

theorem bad_le (v : Two.Consistent S K)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε) (q : Nat) :
    draws S q {x | ¬ Good x} ≤ (((q+1) * (q+4) : Nat) : ℝ≥0∞) * ε := by
  have eq : {x : Draw P q | ¬ Good x} = ⋃ i, ⋃ u, {x | ¬ GoodAt x u i} := by
    ext x
    simp only [Good, Set.mem_iUnion, Set.mem_ofPred_eq, not_forall]
  rw [eq, ← show (∑ i : Slot q, ∑ _ : Bool, (i.val + 2)) = (q+1) * (q+4) from total _,
    Nat.cast_sum, Finset.sum_mul]
  apply (measure_iUnion_fintype_le _ _).trans
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun u _ ↦ bad_at v fixed i u)

theorem failure_le (v : Two.Consistent S K)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (scope : ∀ᵐ x ∂draws S q, Allowed K e k A x) (w : Nat → Bool) :
    law (draws S q) (uniform n) {ω |
      ¬ ((generate q K e).controller.final A k w ω).Correct ∨
        ((generate q K e).controller.source.game.run A k w ω).autoWin = true} ≤
      (((q+1) * (q+4) : Nat) : ℝ≥0∞) * ε := by
  have left : MeasurePreserving Prod.fst (law (draws S q) (uniform n)) (draws S q) :=
    measurePreserving_fst
  have le := bad_le v fixed q
  rw [← left.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet] at le
  refine le_trans (measure_mono_ae ?_) le
  refine (left.quasiMeasurePreserving.ae ((valid S q v).and scope)).mono fun ω ha bad good ↦ ?_
  have h := correct (ω := ω) w ha.1 ha.2 good
  exact bad.elim (fun hn ↦ hn h.1) (fun he ↦ Bool.false_ne_true (h.2.symm.trans he))

end Proofs.BeeKEM.Security.Live.Repeated

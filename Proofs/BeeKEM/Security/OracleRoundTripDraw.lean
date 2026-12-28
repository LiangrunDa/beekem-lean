module

public import Proofs.BeeKEM.Security.OracleRoundTripLaw
public import Proofs.BeeKEM.Security.WideCorrectPoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

namespace RoundTrip

open Batch.Path (Sources)
open Live.Wide
open Live.Phase.Learning.Meter (Primitive)

open Live.Wide.Correct
open SingleChallenge

variable {P : Suite} {n m q h : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

def Marginal : Prop := MeasurePreserving Prod.snd S.root S.pairs

variable {S}

theorem marginal (root : S.root = (S.pairs.map Prod.fst).prod S.pairs) : Marginal S := by
  unfold Marginal
  rw [root]
  exact measurePreserving_snd

theorem parent (root : Marginal S) (l : Fin h) :
    MeasurePreserving Prod.snd (parentLaw S l) S.pairs := by
  unfold parentLaw
  split
  · refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_map measurable_snd promote_measurable]
    exact Measure.map_id
  · exact root

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

omit [Countable P.DK] [MeasurableSingletonClass P.DK] in
theorem draw (root : Marginal S) (l : Fin h) :
    Batch.Root.inputs (parentLaw S l) S.pairs S.coins 1 (OneSession.Joint.badDraw P) =
      actualError S := by
  have k := (MeasurePreserving.id S.pairs).prod
    (measurePreserving_eval (fun _ : Fin 1 ↦ S.pairs.map Prod.fst) 0)
  have c := measurePreserving_eval (fun _ : Fin 1 ↦ S.coins) 0
  have p := (parent root l).prod (k.prod c)
  unfold actualError
  rw [← p.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  rfl

omit [Countable P.DK] [MeasurableSingletonClass P.DK] in
theorem call (root : Marginal S) (i : Live.Wide.Slot q) (l : Fin h) {a : Address m q h} (ha : old i a) :
    draws S m q h {x | ¬ (check x i l a).ok} = actualError S := by
  change draws S m q h (drawFor i l a ⁻¹' OneSession.Joint.badDraw P) = _
  rw [(draw_preserving S i l ha).measure_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  exact draw root l

omit [Countable P.DK] [MeasurableSingletonClass P.DK] in
theorem bad (root : Marginal S) (m q h : Nat) :
    draws S m q h {x | ¬ Good x} ≤ (((q+1)*h*count m q h : Nat) : ℝ≥0∞) * actualError S := by
  let I := Live.Wide.Slot q × Fin h × Address m q h
  let E (t : I) := {x : Draw P m q h | ¬ (check x t.1 t.2.1 (limit t.1 t.2.2)).ok}
  have cover : {x : Draw P m q h | ¬ Good x} ⊆ ⋃ t, E t := by
    intro x hx
    by_contra miss
    apply hx
    intro i l a ha
    by_contra fail
    apply miss
    exact Set.mem_iUnion.mpr ⟨(i,l,a),by simpa only [E,Set.mem_ofPred_eq,limit_of_old i ha] using fail⟩
  have size : Fintype.card I = (q+1)*h*count m q h := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_congr (code m q h)]
    simp [Index, Nat.mul_assoc]
  apply ((measure_mono cover).trans (measure_iUnion_fintype_le _ _)).trans
  calc
    _ ≤ ∑ _t : I, actualError S := Finset.sum_le_sum fun t _ ↦
      (call root t.1 t.2.1 (limit_old _ t.2.2)).le
    _ = _ := by simp [nsmul_eq_mul,size]

end RoundTrip

end Proofs.BeeKEM.Security.Oracle.RandomBits

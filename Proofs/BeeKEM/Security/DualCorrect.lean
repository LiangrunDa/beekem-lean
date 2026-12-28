module

public import Proofs.BeeKEM.Security.DualBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Dual

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n : Nat} {K : Keys P} {e : P.SK ↪ Bits n}
    {A : Game.Player Bool (Pair.Response P n)} {k q : Nat}

def ReliableBoth (x : Draw P) : Prop := ∀ u, Reliable (get x u)

theorem correct {ω : Coins (Draw P) (Bits n)} (w : Nat → Bool)
    (v : Valid K ω.1) (many : Allowed K e k A ω.1) (good : ReliableBoth ω.1) :
    ((generate K e).controller.final A k w ω).Correct ∧
      ((generate K e).controller.source.game.run A k w ω).autoWin = false := by
  let I := (generate K e).publicInputs ω.1
  apply (generate K e).multi_correct k ω w (roots := permitted I) many
  rintro _ ⟨u, rfl⟩
  exact Two.plan_ok u _ (other_key K e ω.1 u) (v u) (good u)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable {S : Sources P Unit} {ε : ℝ≥0∞}

theorem unreliable_le
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε) :
    draws S {x | ¬ ReliableBoth x} ≤ 4 * ε := by
  let B := {x : Two.Draw P | ¬ Reliable x}
  have eq : {x : Draw P | ¬ ReliableBoth x} =
      ((fun x ↦ get x false) ⁻¹' B) ∪ ((fun x ↦ get x true) ⁻¹' B) := by
    ext x
    simp [ReliableBoth, B, Bool.forall_bool, or_iff_not_imp_left]
  rw [eq]
  refine (measure_union_le _ _).trans ?_
  rw [(get_preserving S false).measure_preimage (Set.to_countable B).measurableSet.nullMeasurableSet,
    (get_preserving S true).measure_preimage (Set.to_countable B).measurableSet.nullMeasurableSet]
  have le := Two.unreliable_le (S := S) fixed
  exact (add_le_add le le).trans (by rw [← add_mul]; norm_num)

theorem failure_le (v : Two.Consistent S K)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (many : ∀ᵐ x ∂draws S, Allowed K e k A x) (w : Nat → Bool) :
    law (draws S) (uniform n) {ω |
      ¬ ((generate K e).controller.final A k w ω).Correct ∨
        ((generate K e).controller.source.game.run A k w ω).autoWin = true} ≤ 4 * ε := by
  have left : MeasurePreserving Prod.fst (law (draws S) (uniform n)) (draws S) :=
    measurePreserving_fst
  have le := unreliable_le (S := S) fixed
  rw [← left.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet] at le
  refine le_trans (measure_mono_ae ?_) le
  refine (left.quasiMeasurePreserving.ae ((valid S v).and many)).mono fun ω ha bad good ↦ ?_
  have h := correct (ω := ω) w ha.1 ha.2 good
  exact bad.elim (fun hn ↦ hn h.1) (fun he ↦ Bool.false_ne_true (h.2.symm.trans he))

end Proofs.BeeKEM.Security.Live.Dual

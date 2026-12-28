module

public import Proofs.BeeKEM.Security.TwoBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Two

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n : Nat} {K : Keys P} {e : P.SK ↪ Bits n}
    {A : Game.Player Bool (Pair.Response P n)} {k q : Nat}

theorem plan_ok {x : Draw P} (u : Bool) (a : Bool → P.PK) (other : a (!u) = peer x)
    (v : Valid K x) (good : Reliable x) :
    ((group (P := P) a).plan K u (tape x)).Ok := by
  rw [plan_eq u a other v]
  intro c mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact good 1 0
  · exact good 0 0

theorem correct {ω : Coins (Draw P) (Bits n)} (w : Nat → Bool)
    (v : Valid K ω.1) (one : Single K e k A ω.1) (good : Reliable ω.1) :
    ((generate K e).controller.final A k w ω).Correct ∧
      ((generate K e).controller.source.game.run A k w ω).autoWin = false :=
  (generate K e).single_correct k ω w one
    (plan_ok false ((generate K e).initial ω.1) rfl v good)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {S : Sources P Unit} {ε : ℝ≥0∞}

theorem unreliable_le
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε) :
    S.inputs width {x | ¬ Reliable x} ≤ 2 * ε := by
  simpa [width] using S.unreliable_le width fixed

theorem failure_le (v : Consistent S K)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (one : ∀ᵐ x ∂S.inputs width, Single K e k A x) (w : Nat → Bool) :
    law (S.inputs width) (uniform n) {ω |
      ¬ ((generate K e).controller.final A k w ω).Correct ∨
        ((generate K e).controller.source.game.run A k w ω).autoWin = true} ≤ 2 * ε := by
  have left : MeasurePreserving Prod.fst (law (S.inputs width) (uniform n)) (S.inputs width) :=
    measurePreserving_fst
  have le := unreliable_le (S := S) fixed
  rw [← left.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet] at le
  refine le_trans (measure_mono_ae ?_) le
  refine (left.quasiMeasurePreserving.ae (v.valid.and one)).mono fun ω ha bad good ↦ ?_
  have h := correct (ω := ω) w ha.1 ha.2 good
  exact bad.elim (fun hn ↦ hn h.1) (fun he ↦ Bool.false_ne_true (h.2.symm.trans he))

end Proofs.BeeKEM.Security.Live.Two

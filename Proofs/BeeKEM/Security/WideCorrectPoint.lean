module

public import Proofs.BeeKEM.Security.WideCorrectBudget

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Correct

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat} {K : Keys P}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {S : Sources P Unit} {ε : ℝ≥0∞}

theorem pointwise (hh : 0 < h) (v : Two.Consistent S K) (e : P.SK ↪ Bits n)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (A : Coins (Draw P m q h) (Bits n) →
      Game.Player (User m) (Controller.Reply n (Reply (User m) P)))
    (k : Nat) (w : Nat → Bool)
    (scope : ∀ᵐ ω ∂law (draws S m q h) (uniform n),
      InRange (generate m q h hh K e) (A ω) k w ω) :
    let D := (generate m q h hh K e).controller
    law (draws S m q h) (uniform n) {ω | ¬ (D.final (A ω) k w ω).Correct ∨
      (D.source.game.run (A ω) k w ω).autoWin = true} ≤
        (((q+1) * h * count m q h : Nat) : ℝ≥0∞) * ε := by
  have left : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
    measurePreserving_fst
  have le := bad_le fixed m q h
  rw [← left.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet] at le
  refine le_trans (measure_mono_ae ?_) le
  refine ((left.quasiMeasurePreserving.ae (valid S m q h v)).and scope).mono fun ω h bad good ↦ ?_
  have ok := correct hh h.1 good h.2
  exact bad.elim (fun hn ↦ hn ok.1) (fun he ↦ Bool.false_ne_true (ok.2.symm.trans he))

end Proofs.BeeKEM.Security.Live.Wide.Correct

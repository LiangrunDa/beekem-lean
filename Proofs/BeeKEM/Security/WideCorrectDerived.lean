module

public import Proofs.BeeKEM.Security.WideCorrectPoint
public import Proofs.BeeKEM.Security.WideScore
public import Proofs.BeeKEM.Security.LiveDerivedAdapt

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k : Nat} {K : Keys P}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {S : Sources P Unit} {ε : ℝ≥0∞}

theorem Correct.derived (hh : 0 < h) (v : Two.Consistent S K) (e : P.SK ↪ Bits n)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (f : Transform (Draw P m q h) n) (A : Draw P m q h → Player P n m)
    (k : Nat) (w : Nat → Bool)
    (scope : ∀ᵐ ω ∂law (draws S m q h) (uniform n),
      let D := generate m q h hh K e
      InRange D (D.adapt f k ω.1 w (A ω.1)) k w ω) :
    let D := generate m q h hh K e
    law (draws S m q h) (uniform n) {ω | ¬ (D.derivedFinal f (A ω.1) k w ω).Correct ∨
      ((D.derived f).game.run (A ω.1) k w ω).autoWin = true} ≤
        (((q+1) * h * count m q h : Nat) : ℝ≥0∞) * ε := by
  let D := generate m q h hh K e
  have le := pointwise hh v e fixed (fun ω ↦ D.adapt f k ω.1 w (A ω.1)) k w scope
  refine le_trans (measure_mono ?_) le
  intro ω
  simp only [Set.mem_ofPred_eq, Data.adapt_final, Data.adapt_run]
  exact id

theorem derived_failure_le (hh : 0 < h) (v : Two.Consistent S K) (e : P.SK ↪ Bits n)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (f : Transform (Draw P m q h) n) (A : Draw P m q h → Player P n m)
    (queries : ∀ x, Game.QueryBound (A x) (q+1))
    (scope : ∀ᵐ x ∂draws S m q h,
      ((generate m q h hh K e).publicInputs x).Multi k (A x) (fun p ↦ p.tree.depth = h))
    (w : Nat → Bool) :
    let D := generate m q h hh K e
    law (draws S m q h) (uniform n) {ω | ¬ (D.derivedFinal f (A ω.1) k w ω).Correct ∨
      ((D.derived f).game.run (A ω.1) k w ω).autoWin = true} ≤
        (((q+1) * h * count m q h : Nat) : ℝ≥0∞) * ε := by
  let D := generate m q h hh K e
  have left : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
    measurePreserving_fst
  apply Correct.derived hh v e fixed f A k w
  refine (left.quasiMeasurePreserving.ae scope).mono fun ω many ↦ ?_
  have adapted := D.adapt_multi f k ω.1 w many
  exact Correct.in_range (D.adapt_bound f k ω.1 w (queries ω.1))
    ((adapted.mono (fun _ eq ↦ eq.le)).open_of (fun _ _ ↦ True))

theorem derived_failure_of_queries (hh : 0 < h) (v : Two.Consistent S K) (e : P.SK ↪ Bits n)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (f : Transform (Draw P m q h) n) (A : Draw P m q h → Player P n m)
    (queries : ∀ x, Game.QueryBound (A x) (q+1)) (room : Nat.clog 2 (q+2) ≤ h)
    (k : Nat) (w : Nat → Bool) :
    let D := generate m q h hh K e
    law (draws S m q h) (uniform n) {ω | ¬ (D.derivedFinal f (A ω.1) k w ω).Correct ∨
      ((D.derived f).game.run (A ω.1) k w ω).autoWin = true} ≤
        (((q+1) * h * count m q h : Nat) : ℝ≥0∞) * ε := by
  let D := generate m q h hh K e
  apply Correct.derived hh v e fixed f A k w
  exact Filter.Eventually.of_forall fun ω ↦
    Correct.in_range_of_queries (D.adapt_bound f k ω.1 w (queries ω.1)) room ω w

end Proofs.BeeKEM.Security.Live.Wide

module

public import Proofs.BeeKEM.Security.CommonIntervalGroupTable
public import Proofs.BeeKEM.Security.CommonIntervalRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Grid

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {P : Suite} {n m q k h d L w : Nat} {use : Access m}
    {F : Template m q L w}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

def Runs (F : Template m q L w) (d : Nat) (hh : 0 < h) (K : Keys P)
    (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) (S : Sources P Unit)
    (A : Derived.Tagged P n m q) (k : Nat) (use : Access m) : Prop :=
  ∀ᵐ x ∂draws S m q h, ∀ y,
    let D := generate m q h hh K e
    let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
    Game.Accept k true t → Fits F d k use t

variable {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} {S : Sources P Unit} {A : Derived.Tagged P n m q}

theorem Runs.missed (good : Runs F d hh K e f S A k use) (T : Table w d) :
    Residual.missed ((menu F T).chosen k use) hh K e f S A k false = 0 := by
  apply Residual.missed_eq_zero
  exact good.mono fun _ covers y score ↦ (covers y score).chosen T

theorem Runs.of_logs
    (ok : ∀ t : Transcript (User m), Timing.Actual t.dag t.log → BeePred t.dag k t.log →
      Fits F d k use t) : Runs F d hh K e f S A k use := by
  refine Filter.Eventually.of_forall fun x y score ↦ ?_
  exact ok _ (Timing.actual_derived (generate m q h hh K e) k (x,y)
    (fun _ ↦ false) (A (Derived.tags x)) f) score.1

theorem Runs.of_groups {key : Grouping.Labels q}
    (cover : ∀ᵐ x ∂draws S m q h, ∀ y,
      let D := generate m q h hh K e
      let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
      Game.Accept k true t → Grouping.Covers key use t d) :
    Runs (Grouping.allUsers m key) d hh K e f S A k use := by
  refine cover.mono fun x groups y score ↦ ?_
  exact (groups y score).fits (Timing.actual_derived (generate m q h hh K e) k (x,y)
    (fun _ ↦ false) (A (Derived.tags x)) f) score.1

theorem Runs.of_dense {a : Nat} (wired : F.Wired)
    (good : ∀ᵐ x ∂draws S m q h, ∀ y,
      let D := generate m q h hh K e
      let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
      Game.Accept k true t → ¬ Sample.scarce F.menu k use t a) :
    Runs F (Pins.pinBudget a) hh K e f S A k use :=
  good.mono fun _ dense y score ↦ Fits.of_dense wired (dense y score)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]

theorem Runs.gap (good : Runs F d hh K e f S A k use) (T : Table w d) :
    Residual.gap ((menu F T).chosen k use) hh K e f S A k = 0 :=
  Residual.diff_zero _ _ _ _ _ _ (good.missed T)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Grid

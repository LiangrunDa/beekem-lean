module

public import Proofs.BeeKEM.Security.CommonIntervalMenu
public import Proofs.BeeKEM.Security.ResidualSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {P : Suite} {n m q h k : Nat} {use : Access m}

section Trace

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
  (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) (B : Player P n m)

local notation "run" => Public.visible (Game.run (Source.game (Data.derived D f)) B k w ω)

theorem chosen_derived (safe : BeePred (run).dag k (run).log)
    (cover : Covers q use (run)) : (menu m q).chosen k use (run) = true :=
  cover.chosen (Timing.actual_derived D k ω w B f) safe

theorem valid_derived {lo hi : Slot q} {b : User m}
    (safe : BeePred (run).dag k (run).log) (top : Latest use (run).log hi)
    (after : After use (run).log lo)
    (recover : Select.Interval.Recovery (run).dag (run).log lo hi b) :
    ValidMask use k (run) (Select.Interval.mask (some b) lo hi) :=
  valid_of_recovery (Timing.actual_derived D k ω w B f) safe top after recover

theorem shared_derived {lo : Slot q} {b : User m}
    (safe : BeePred (run).dag k (run).log)
    (recover : ∀ i, Targets use (run).log i →
      Select.Interval.Recovery (run).dag (run).log lo i b) :
    (menu m q).chosen k use (run) = true :=
  chosen_derived D f k ω w B safe (Covers.of_shared recover)

end Trace

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
  [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

def Covered (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (S : Sources P Unit)
    (A : Derived.Tagged P n m q) (k : Nat) (use : Access m) : Prop :=
  ∀ᵐ x ∂draws S m q h, ∀ y,
    let D := generate m q h hh K e
    let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
    Game.Accept k true t → Covers q use t

variable {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n} {f : Transform (Draw P m q h) n}
  {S : Sources P Unit} {A : Derived.Tagged P n m q}

theorem Covered.missed (ok : Covered hh K e f S A k use) :
    Residual.missed ((menu m q).chosen k use) hh K e f S A k false = 0 := by
  apply Residual.missed_eq_zero
  refine ok.mono fun x covers y score ↦ ?_
  exact chosen_derived _ _ k (x,y) _ _ score.1 (covers y score)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]

theorem Covered.gap (ok : Covered hh K e f S A k use) :
    Residual.gap ((menu m q).chosen k use) hh K e f S A k = 0 :=
  Residual.diff_zero _ _ _ _ _ _ ok.missed

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval

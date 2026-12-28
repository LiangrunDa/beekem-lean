module

public import Proofs.BeeKEM.Security.PinsPositions
public import Proofs.BeeKEM.Security.LotteryBudget

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Pins

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M : Nat}

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit) (A : Derived.Tagged P n m q) (k : Nat)

def Small (d : Nat) (b : Bool) : Prop :=
  ∀ᵐ x ∂draws S m q h, ∀ y,
    let D := generate m q h hh K e
    let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ b) (x,y))
    clear q k t = true → ∀ i : Slot q, Screen.Accept k i.val t → (positions k i t).card ≤ d

theorem small_of_places (b : Bool) (few : Cover.Small hh K e f S A k d b) :
    Small hh K e f S A k d b := by
  refine few.mono fun x hx y ↦ ?_
  intro D t ok i sc
  exact (Finset.card_le_card (subset ((clear_iff t).mp ok i sc))).trans (hx y i sc)

theorem small (limit : ∀ a, Game.QueryBound (A a) (q+1)) (b : Bool) :
    Small hh K e f S A k (q-1) b :=
  small_of_places hh K e f S A k b (Cover.small hh K e f S A k limit b)

theorem gap_eq (few : ∀ b, Small hh K e f S A k d b) :
    Residual.gap (guess m q d k).ok hh K e f S A k =
      Residual.gap (clear q k) hh K e f S A k := by
  refine gap_congr hh K e f S A k fun b ↦ (few b).mono fun x hx y ↦ ?_
  intro D t _
  change (clear q k t && sparse d k (positions k) t) = _
  cases pass : clear q k t with
  | false => rfl
  | true => exact (sparse_iff ..).mpr (hx y pass)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Pins

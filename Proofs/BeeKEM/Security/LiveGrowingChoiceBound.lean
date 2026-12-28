module

public import Proofs.BeeKEM.Security.LiveGrowingChoiceLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice

open MeasureTheory IdealSecret SingleChallenge Batch.Path Wide

variable {P : Suite} {m n q h r : Nat} {a b : User m} {xs : List (User m)}

def schedule (a b : User m) (l : Nat) (limit : cost l r + 1 ≤ q) :=
  table a b l q (by unfold cost at limit; omega)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat)
    (good : (a :: b :: xs).Nodup) (room : Nat.clog 2 (q+2) < h)
    (limit : cost xs.length r + 1 ≤ q)

include good limit in
theorem possible (pick : Decide (User m) P) (guess : Judges (User m) P n) :
    (schedule a b xs.length limit).targets.Covers (player a b xs r pick guess) k :=
  covered k r pick guess good _

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (S : Sources P Unit)

include good room limit

theorem original_scope (pick : Decide (User m) P) (guess : Judges (User m) P n) :
    Select.Original (scheme a b q) hh K e S (player a b xs r pick guess) k :=
  ae_of_all _ fun x ↦ ready hh K e x Data.unchanged k r pick guess good room limit

theorem scope (f : Transform (Draw P m q h) n)
    (pick : (Wide.Slot q → P.PK) → Decide (User m) P)
    (guess : (Wide.Slot q → P.PK) → Judges (User m) P n) :
    Select.Scope (scheme a b q) hh K e f S (fun tag ↦ player a b xs r (pick tag) (guess tag)) k :=
  ae_of_all _ fun x ↦ ready hh K e x f k r _ _ good room limit

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {K S} (fill : P.SK) (pad : Bits n) (v : Two.Consistent S K)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include v independent

theorem original_bound (pick : Decide (User m) P) (guess : Judges (User m) P n) :
    let A := player a b xs r pick guess
    let D := (schedule a b xs.length limit).cells (Select.rawCells (scheme a b q) hh e fill k A pad)
    let s := Plain.supply S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k ≤
      16 * h * (|diff (Raw.testH D s)| + |diff (Raw.testE D s)| + |diff (Raw.testOut D s)|) := by
  let J := schedule a b xs.length limit
  have ok := J.raw_bound fill pad v room independent
    ((bound a b xs r pick guess).mono (Nat.succ_le_succ limit))
    (original_scope hh K e k good room limit S pick guess)
    (J.targets.scores _ _ _ _ (fun _ ↦ possible k good limit pick guess))
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_one, mul_one] at ok
  exact ok

theorem derived_bound {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (pick : (Wide.Slot q → P.PK) → Decide (User m) P)
    (guess : (Wide.Slot q → P.PK) → Judges (User m) P n) :
    let A := fun tag ↦ player a b xs r (pick tag) (guess tag)
    let D := (schedule a b xs.length limit).cells (Select.flexCells (scheme a b q) hh enc fill k A pad)
    let s := Plain.supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      16 * h * (|diff (Flex.testH D s)| + |diff (Flex.testE D s)|) := by
  let J := schedule a b xs.length limit
  have ok := J.flex_bound fill pad v room independent parse
    (fun tag ↦ (bound a b xs r (pick tag) (guess tag)).mono (Nat.succ_le_succ limit))
    (scope hh K e k good room limit S _ pick guess) uniformKey
    (J.targets.scores _ _ _ _ (fun _ ↦ possible k good limit _ _))
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_one, mul_one] at ok
  exact ok

end Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice

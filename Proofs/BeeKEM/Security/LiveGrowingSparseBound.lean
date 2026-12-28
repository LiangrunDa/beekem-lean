module

public import Proofs.BeeKEM.Security.LiveGrowingSparse

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery.Four

open MeasureTheory IdealSecret SingleChallenge Batch.Path Wide

variable {P : Suite} {m n q h r : Nat} {a b : User m} {xs : List (User m)}

def schedule (a : User m) (l : Nat) (limit : cost l r + 1 ≤ q) :=
  table a l q (by unfold cost at limit; omega)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat)
    (good : (a :: b :: xs).Nodup) (room : Nat.clog 2 (q+2) < h)
    (limit : cost xs.length r + 1 ≤ q)

include good limit in
theorem possible (guess : Live.Wave.Round.Judge (User m) P n) :
    (schedule a xs.length limit).targets.Covers (player a b xs r guess) k :=
  covered k r guess good _

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (S : Sources P Unit)

include good room limit

theorem original_scope (guess : Live.Wave.Round.Judge (User m) P n) :
    Select.Original (scheme a q) hh K e S (player a b xs r guess) k :=
  ae_of_all _ fun x ↦ ready hh K e x Data.unchanged k r guess good room limit

theorem scope (f : Transform (Draw P m q h) n)
    (guess : (Wide.Slot q → P.PK) → Live.Wave.Round.Judge (User m) P n) :
    Select.Scope (scheme a q) hh K e f S (fun tag ↦ player a b xs r (guess tag)) k :=
  ae_of_all _ fun x ↦ ready hh K e x f k r _ good room limit

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {K S} (fill : P.SK) (pad : Bits n) (v : Two.Consistent S K)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include v independent

theorem original (guess : Live.Wave.Round.Judge (User m) P n) :
    let A := player a b xs r guess
    let D := (schedule a xs.length limit).cells (Select.rawCells (scheme a q) hh e fill k A pad)
    let s := Plain.supply S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k ≤
      8 * h * (|diff (Raw.testH D s)| + |diff (Raw.testE D s)| + |diff (Raw.testOut D s)|) := by
  let J := schedule a xs.length limit
  have ok := J.raw_bound fill pad v room independent
    ((bound a b xs r guess).mono (Nat.succ_le_succ limit))
    (original_scope hh K e k good room limit S guess)
    (J.targets.scores _ _ _ _ (fun _ ↦ possible k good limit guess))
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_one, mul_one] at ok
  exact ok

theorem derived {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (guess : (Wide.Slot q → P.PK) → Live.Wave.Round.Judge (User m) P n) :
    let A := fun tag ↦ player a b xs r (guess tag)
    let D := (schedule a xs.length limit).cells (Select.flexCells (scheme a q) hh enc fill k A pad)
    let s := Plain.supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      8 * h * (|diff (Flex.testH D s)| + |diff (Flex.testE D s)|) := by
  let J := schedule a xs.length limit
  have ok := J.flex_bound fill pad v room independent parse
    (fun tag ↦ (bound a b xs r (guess tag)).mono (Nat.succ_le_succ limit))
    (scope hh K e k good room limit S _ guess) uniformKey
    (J.targets.scores _ _ _ _ (fun _ ↦ possible k good limit _))
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_one, mul_one] at ok
  exact ok

end Proofs.BeeKEM.Security.Live.Growing.Recovery.Four

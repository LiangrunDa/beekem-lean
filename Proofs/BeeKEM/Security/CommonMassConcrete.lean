module

public import Proofs.BeeKEM.Security.CommonMassFinite
public import Proofs.BeeKEM.Security.CommonConcrete

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

open AllowedTargets

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {hh : 0 < h} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)

variable {J : Design m q k L M} {B : Nat} {use : User m → Nat → Prop}
    (positive : 0 < M) (size : L = M * B) {p : Residual.Rule m} (good : Strong J p use)

include v room independent positive size good

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (reads : Public.Reads use A)

include limit reads

theorem raw_bound :
    let D := combine (Common.rawSet J hh e fill A pad)
    let T := combine (rawSet J p hh e fill A pad)
    let R := Plain.supply S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k ≤
      risk J p hh K e Data.unchanged S (fun _ ↦ A) +
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * (Raw.oneBound D R + Raw.oneBound T R) := by
  intro D T R
  rw [Raw.oneBound_eq D R v.pair, Raw.oneBound_eq T R v.pair, mul_add, add_comm (_ * (_ + _)) (_ * (_ + _)), ← add_assoc]
  refine (Common.raw_bound good.sound fill pad v room positive size independent limit reads).trans
    (add_le_add ((gap_le good).trans (add_le_add le_rfl ?_)) le_rfl)
  rw [raw_signed good fill pad v room positive size independent limit reads,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

include fixed in
theorem raw_guarantee :
    let D := combine (Common.rawSet J hh e fill A pad)
    let T := combine (rawSet J p hh e fill A pad)
    let R := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (risk J p hh K e Data.unchanged S (fun _ ↦ A) +
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * (Raw.oneBound D R + Raw.oneBound T R)) ε := by
  intro D T R
  apply raw_result v fixed room.le limit
  exact raw_bound fill pad v room independent positive size good limit reads

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (reads : ∀ t, Public.Reads use (A t))

include parse limit uniformKey reads

theorem flex_bound :
    let D := combine (Common.flexSet J hh enc fill A pad)
    let T := combine (flexSet J p hh enc fill A pad)
    let R := Plain.supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      risk J p hh K e (Derived.transform enc decode) S A +
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * (Flex.oneBound D R + Flex.oneBound T R) := by
  intro D T R
  rw [Flex.oneBound_eq D R v.pair, Flex.oneBound_eq T R v.pair, mul_add, add_comm (_ * (_ + _)) (_ * (_ + _)), ← add_assoc]
  refine (Common.flex_bound good.sound fill pad v room positive size independent parse limit reads uniformKey).trans
    (add_le_add ((gap_le good).trans (add_le_add le_rfl ?_)) le_rfl)
  rw [flex_signed good fill pad v room positive size independent parse limit reads uniformKey,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact abs_add_le _ _

include fixed in
theorem flex_guarantee :
    let D := combine (Common.flexSet J hh enc fill A pad)
    let T := combine (flexSet J p hh enc fill A pad)
    let R := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (risk J p hh K e (Derived.transform enc decode) S A +
      2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h * (Flex.oneBound D R + Flex.oneBound T R)) ε := by
  intro D T R
  apply flex_result v fixed room.le limit
  exact flex_bound fill pad v room independent positive size good parse limit uniformKey reads

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass

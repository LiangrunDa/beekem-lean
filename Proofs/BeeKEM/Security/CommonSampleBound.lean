module

public import Proofs.BeeKEM.Security.CommonSampleSigned

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Lottery.Retry (mean)
open AllowedTargets

variable {P : Suite} {n m q h k L d M u a r w : Nat}

theorem control {d x y a b c z : ℝ} (eq : d = x + c * a)
    (small : |x| ≤ z + |c * b|) (ca : 0 ≤ c)
    (left : |a| ≤ y) {t : ℝ} (right : |b| ≤ t) :
    |d| ≤ z + c * (y + t) := by
  rw [eq, mul_add, add_comm (c*y) (c*t), ← add_assoc]
  rw [abs_mul, abs_of_nonneg ca] at small
  refine (abs_add_le _ _).trans (add_le_add
    (small.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left right ca))) ?_)
  rw [abs_mul, abs_of_nonneg ca]
  exact mul_le_mul_of_nonneg_left left ca

variable (J : Menus m q u L) (k : Nat) (use : Access m) (p : Residual.Rule m)
    {hh : 0 < h}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {K : Keys P} {S : Sources P Unit} {e : P.SK ↪ Bits n}
    (fill : P.SK) (pad : Bits n) (v : Two.Consistent S K)
    (room : Nat.clog 2 (q+2) < h) (hu : 0 < u)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

variable (permit : Mass.Admits p k)

include v room hu independent permit

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (reads : Public.Reads (accesses use) A)

include limit reads

theorem raw_interval :
    let D := combine (rawScore J k use hh e fill A pad)
    let T := combine (rawProbe J k use p hh e fill A pad)
    let R := Plain.supply S n m q h
    let c := 2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h
    let b := rejected J k use hh K e Data.unchanged S (fun _ ↦ A) false
    let d := diff (Plain.rate (q := q) hh K e S A k)
    c * Raw.oneSum D R - b ≤ d ∧
      d ≤ missed J k use p hh K e Data.unchanged S (fun _ ↦ A) false - b + drift (q := q) k p hh K e Data.unchanged S (fun _ ↦ A) +
        c * (Raw.oneSum D R - Raw.oneSum T R) := by
  intro D T R c b d
  have eq := raw_signed (hh := hh) (e := e) J k use fill pad v room hu independent limit reads
  have probe := raw_monitored (hh := hh) (e := e) J k use p fill pad v room hu independent limit reads permit
  have bounds := interval J k use p hh K e Data.unchanged S (fun _ ↦ A) hu permit
  dsimp only at bounds eq probe
  rw [Raw.oneSum_eq D R v.pair, Raw.oneSum_eq T R v.pair, mul_sub]
  unfold d c b D T R
  rw [eq, ← probe]
  constructor
  · linarith only [bounds.1]
  · linarith only [bounds.2]

theorem raw_bound :
    let D := combine (rawScore J k use hh e fill A pad)
    let T := combine (rawProbe J k use p hh e fill A pad)
    let R := Plain.supply S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) A k ≤
      risk J k use p hh K e Data.unchanged S (fun _ ↦ A) +
        2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h * (Raw.oneBound D R + Raw.oneBound T R) := by
  intro D T R
  have eq := raw_signed (hh := hh) (e := e) J k use fill pad v room hu independent limit reads
  have probe := raw_monitored (hh := hh) (e := e) J k use p fill pad v room hu independent limit reads permit
  have left := transfer J k use p hh K e Data.unchanged S (fun _ ↦ A) hu permit
  rw [probe] at left
  rw [Raw.oneBound_eq D R v.pair, Raw.oneBound_eq T R v.pair]
  exact control eq left (by positivity) ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (reads : ∀ t, Public.Reads (accesses use) (A t))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include parse limit reads uniformKey

theorem flex_interval :
    let D := combine (flexScore J k use hh enc fill A pad)
    let T := combine (flexProbe J k use p hh enc fill A pad)
    let R := Plain.supply S n m q h
    let c := 2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h
    let b := rejected J k use hh K e (Derived.transform enc decode) S A false
    let d := diff (Derived.rate hh K e enc decode S A k)
    c * Flex.oneSum D R - b ≤ d ∧
      d ≤ missed J k use p hh K e (Derived.transform enc decode) S A false - b + drift (q := q) k p hh K e (Derived.transform enc decode) S A +
        c * (Flex.oneSum D R - Flex.oneSum T R) := by
  intro D T R c b d
  have eq := flex_signed (hh := hh) J k use fill pad v room hu independent parse limit reads uniformKey
  have probe := flex_monitored (hh := hh) J k use p fill pad v room hu independent parse limit reads uniformKey permit
  have bounds := interval J k use p hh K e (Derived.transform enc decode) S A hu permit
  dsimp only at bounds eq probe
  rw [Flex.oneSum_eq D R v.pair, Flex.oneSum_eq T R v.pair, mul_sub]
  unfold d c b D T R
  rw [eq, ← probe]
  constructor
  · linarith only [bounds.1]
  · linarith only [bounds.2]

theorem flex_bound :
    let D := combine (flexScore J k use hh enc fill A pad)
    let T := combine (flexProbe J k use p hh enc fill A pad)
    let R := Plain.supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      risk J k use p hh K e (Derived.transform enc decode) S A +
        2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h * (Flex.oneBound D R + Flex.oneBound T R) := by
  intro D T R
  have eq := flex_signed (hh := hh) J k use fill pad v room hu independent parse limit reads uniformKey
  have probe := flex_monitored (hh := hh) J k use p fill pad v room hu independent parse limit reads uniformKey permit
  have left := transfer J k use p hh K e (Derived.transform enc decode) S A hu permit
  rw [probe] at left
  rw [Flex.oneBound_eq D R v.pair, Flex.oneBound_eq T R v.pair]
  exact control eq left (by positivity) (abs_add_le _ _) (abs_add_le _ _)

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample

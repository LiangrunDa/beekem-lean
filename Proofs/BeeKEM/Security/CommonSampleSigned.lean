module

public import Proofs.BeeKEM.Security.CommonSampleIntegral

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Lottery.Retry (mean)
open AllowedTargets

variable {P : Suite} {n m q h k L d M u a r w : Nat}

variable (J : Menus m q u L) (k : Nat) (use : Access m)
    (p : Residual.Rule m) (hh : 0 < h)

def rawScore (e : P.SK ↪ Bits n) (fill : P.SK) (A : Player P n m) (pad : Bits n) :=
  fun s : Fin u ↦ combine (rawSet ((J s).design k use) hh e fill A pad)

def rawProbe (e : P.SK ↪ Bits n) (fill : P.SK) (A : Player P n m) (pad : Bits n) :=
  fun s : Fin u ↦ combine (Mass.rawSet ((J s).design k use) p hh e fill A pad)

def flexScore (enc : P.DK → Bits n) (fill : P.SK) (A : Derived.Tagged P n m q) (pad : Bits n) :=
  fun s : Fin u ↦ combine (flexSet ((J s).design k use) hh enc fill A pad)

def flexProbe (enc : P.DK → Bits n) (fill : P.SK) (A : Derived.Tagged P n m q) (pad : Bits n) :=
  fun s : Fin u ↦ combine (Mass.flexSet ((J s).design k use) p hh enc fill A pad)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {hh} {K : Keys P} {S : Sources P Unit} {e : P.SK ↪ Bits n}
    (fill : P.SK) (pad : Bits n) (v : Two.Consistent S K)
    (room : Nat.clog 2 (q+2) < h) (hu : 0 < u)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

def accesses (use : Access m) : User m → Nat → Prop := fun a c ↦ use a c = true

include v room hu independent

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (reads : Public.Reads (accesses use) A)

include limit reads

theorem raw_signed :
    let D := combine (rawScore J k use hh e fill A pad)
    let R := Plain.supply S n m q h
    diff (Plain.rate (q := q) hh K e S A k) =
      residual J k use hh K e Data.unchanged S (fun _ ↦ A) +
      2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Raw.testH D R) + diff (Raw.testE D R) + diff (Raw.testOut D R)) := by
  intro D R
  apply sub_eq_iff_eq_add'.mp
  rw [residual, ← mean_sub hu]
  rw [show 2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h = 2 * ((L*(q+1) : Nat) : ℝ) * h by
    push_cast; ring]
  apply raw_mean R hu (rawScore J k use hh e fill A pad)
  intro s
  have step := Common.raw_signed (B := L) (hh := hh) (e := e)
    ((J s).sound k use) fill pad v room
    (by decide) (one_mul L).symm independent limit reads
  apply sub_eq_iff_eq_add'.mpr
  simpa only [rawScore, Nat.cast_mul, ← mul_assoc, Menu.design] using step

theorem raw_monitored (permit : Mass.Admits p k) :
    let D := combine (rawProbe J k use p hh e fill A pad)
    let R := Plain.supply S n m q h
    monitored J k use p hh K e Data.unchanged S (fun _ ↦ A) =
      2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Raw.testH D R) + diff (Raw.testE D R) + diff (Raw.testOut D R)) := by
  intro D R
  rw [show 2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h = 2 * ((L*(q+1) : Nat) : ℝ) * h by
    push_cast; ring]
  apply raw_mean R hu (rawProbe J k use p hh e fill A pad)
  intro s
  have step := Mass.raw_signed (B := L) (hh := hh) (e := e)
    (Mass.menu (J s) k use permit) fill pad v room
    (by decide) (one_mul L).symm independent limit reads
  simpa only [rawProbe, Nat.cast_mul, ← mul_assoc, Menu.design] using step

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (reads : ∀ t, Public.Reads (accesses use) (A t))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include parse limit reads uniformKey

theorem flex_signed :
    let D := combine (flexScore J k use hh enc fill A pad)
    let R := Plain.supply S n m q h
    diff (Derived.rate hh K e enc decode S A k) =
      residual J k use hh K e (Derived.transform enc decode) S A +
      2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Flex.testH D R) + diff (Flex.testE D R)) := by
  intro D R
  apply sub_eq_iff_eq_add'.mp
  rw [residual, ← mean_sub hu]
  rw [show 2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h = 2 * ((L*(q+1) : Nat) : ℝ) * h by
    push_cast; ring]
  apply flex_mean R hu (flexScore J k use hh enc fill A pad)
  intro s
  have step := Common.flex_signed (B := L) (hh := hh)
    ((J s).sound k use) fill pad v room
    (by decide) (one_mul L).symm independent parse limit reads uniformKey
  apply sub_eq_iff_eq_add'.mpr
  simpa only [flexScore, Nat.cast_mul, ← mul_assoc, Menu.design] using step

theorem flex_monitored (permit : Mass.Admits p k) :
    let D := combine (flexProbe J k use p hh enc fill A pad)
    let R := Plain.supply S n m q h
    monitored J k use p hh K e (Derived.transform enc decode) S A =
      2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (diff (Flex.testH D R) + diff (Flex.testE D R)) := by
  intro D R
  rw [show 2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h = 2 * ((L*(q+1) : Nat) : ℝ) * h by
    push_cast; ring]
  apply flex_mean R hu (flexProbe J k use p hh enc fill A pad)
  intro s
  have step := Mass.flex_signed (B := L) (hh := hh)
    (Mass.menu (J s) k use permit) fill pad v room
    (by decide) (one_mul L).symm independent parse limit reads uniformKey
  simpa only [flexProbe, Nat.cast_mul, ← mul_assoc, Menu.design] using step

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample

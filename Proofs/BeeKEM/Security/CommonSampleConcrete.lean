module

public import Proofs.BeeKEM.Security.CommonSampleBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Lottery.Retry (mean)
open AllowedTargets

variable {P : Suite} {n m q h k L d M u a r w : Nat}

variable (C : Menu m q w) (k : Nat) (use : Access m) (p : Residual.Rule m)
    {hh : 0 < h}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {K : Keys P} {S : Sources P Unit} {e : P.SK ↪ Bits n}
    (fill : P.SK) (pad : Bits n) (v : Two.Consistent S K)
    (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (pos : 0 < a) (rep : 0 < r) (permit : Mass.Admits p k)

include v room independent fixed permit

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (reads : Public.Reads (accesses use) A)

include limit reads

theorem raw_guarantee :
    let J := sample C (Nat.mul_pos pos rep)
    let D := combine (rawScore J k use hh e fill A pad)
    let T := combine (rawProbe J k use p hh e fill A pad)
    let R := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (cost C k use p hh K e Data.unchanged S (fun _ ↦ A) a r +
        2 * ((a*r : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (Raw.oneBound D R + Raw.oneBound T R)) ε := by
  intro J D T R
  apply raw_result v fixed room.le limit
  exact (raw_bound J k use p fill pad v room (full C _) independent permit limit reads).trans
    (add_le_add (risk_le C k use p hh K e Data.unchanged S (fun _ ↦ A) pos rep) le_rfl)

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (reads : ∀ t, Public.Reads (accesses use) (A t))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include parse limit reads uniformKey

theorem flex_guarantee :
    let J := sample C (Nat.mul_pos pos rep)
    let D := combine (flexScore J k use hh enc fill A pad)
    let T := combine (flexProbe J k use p hh enc fill A pad)
    let R := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (cost C k use p hh K e (Derived.transform enc decode) S A a r +
        2 * ((a*r : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (Flex.oneBound D R + Flex.oneBound T R)) ε := by
  intro J D T R
  apply flex_result v fixed room.le limit
  exact (flex_bound J k use p fill pad v room (full C _) independent permit parse limit reads uniformKey).trans
    (add_le_add (risk_le C k use p hh K e (Derived.transform enc decode) S A pos rep) le_rfl)

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample

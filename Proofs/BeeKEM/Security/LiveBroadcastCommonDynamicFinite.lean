module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicBias
public import Proofs.BeeKEM.Security.CommonRouteMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path AllowedTargets
open Common.Route (rawSet flexSet fromInitial fromHeader)
open scoped ENNReal

variable {m n q h limit more : Nat} {a : User m}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n} {S : Sources P Unit}
    (fill : P.SK) (pad : Bits n) (v : Two.Consistent S K)
    (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (edge_le : edge limit more ≤ q+1)

include v room independent fixed edge_le

theorem raw_bound {A : Player P n m} {sel : Early P m limit}
    (plan : Policy a more sel A) (queries : Game.QueryBound A (q+1)) (k : Nat) :
    let D := combine (rawSet (design a more q k)
      (fun _ ↦ fromInitial (fun u ↦ decide (some u ≠ some a)) sel) hh e fill A pad)
    let S' := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (2 * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D S') ε := by
  simpa only [Nat.cast_one, mul_one] using!
    Common.Route.raw_initial (fun j : Fin (limit+1) ↦ menu a j.val more q)
      (fun _ ↦ Common.all m) k fill pad v room independent fixed sel
      (fun _ u ↦ decide (some u ≠ some a)) (fun _ _ ↦ rfl)
      queries (ae_of_all _ fun _ ↦ by simpa only [Common.all, eq_self] using Public.Reads.all A)
      (full_original hh K e S edge_le plan k)

theorem flex_bound {A : Derived.Tagged P n m q} {sel : Named P m q limit}
    {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (plan : ∀ ids, Policy a more (sel ids) (A ids))
    (queries : ∀ ids, Game.QueryBound (A ids) (q+1)) (k : Nat) :
    let D := combine (flexSet (design a more q k)
      (fun _ ↦ fromHeader (fun _ u ↦ decide (some u ≠ some a)) sel) hh enc fill A pad)
    let S' := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (2 * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D S') ε := by
  simpa only [Nat.cast_one, mul_one] using!
    Common.Route.flex_header (fun j : Fin (limit+1) ↦ menu a j.val more q)
      (fun _ ↦ Common.all m) k fill pad v room independent fixed sel
      (fun _ _ u ↦ decide (some u ≠ some a)) (fun _ _ _ ↦ rfl) parse uniformKey
      queries (ae_of_all _ fun x ↦ by simpa only [Common.all, eq_self] using Public.Reads.all (A (Derived.tags x)))
      (full hh K e (Derived.transform enc decode) S plan edge_le k)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

module

public import Proofs.BeeKEM.Security.CommonAutoExpected

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open AllowedTargets

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable [Countable X]

variable (C : X → Menu m q L) (k : Nat) {hh : 0 < h} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)

include v room independent fixed

theorem raw_expected (mark : User m → Bool) (B : Observer P n m X) {A : Player P n m}
    (limit : Game.QueryBound A (q+1)) :
    let J := plan C (all m) k
    let T := (decideTree (q := q) mark hh fill (plain e) k (opening mark B A)).remember
    let pick := original J T
    let D := combine (Route.rawSet (rules C k) pick hh e fill A pad)
    let E := combine (Census.rawSet (rules C k) (Mass.any m) pick hh e fill A pad)
    let S' := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (expected C k (fun _ ↦ mark) (fun _ ↦ B) (generate m q h hh K e) Data.unchanged (fun _ ↦ A) S +
        2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h * (Raw.oneBound D S' + Raw.oneBound E S')) ε := by
  intro J T pick D E S'
  rw [← expected_eq C k (fun _ ↦ mark) (fun _ ↦ B) Data.unchanged (fun _ ↦ A) S hh fill (plain e) (plain_matches e) v]
  exact Census.raw_guarantee fill pad v room (by decide) (one_mul L).symm independent
    (stable J (fun _ ↦ T)) fixed limit (audit C k (fun _ ↦ A) S _) (raw_match J K T)

theorem flex_expected (mark : Starts P m q) (B : Observers P n m q X)
    {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) :
    let J := plan C (all m) k
    let T := trees k mark B A hh fill (derived enc)
    let pick := exported J T
    let D := combine (Route.flexSet (rules C k) pick hh enc fill A pad)
    let E := combine (Census.flexSet (rules C k) (Mass.any m) pick hh enc fill A pad)
    let S' := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (expected C k mark B (generate m q h hh K e) (Derived.transform enc decode) A S +
        2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h * (Flex.oneBound D S' + Flex.oneBound E S')) ε := by
  intro J T pick D E S'
  rw [← expected_eq C k mark B (Derived.transform enc decode) A S hh fill (derived enc) (derived_matches enc parse) v]
  exact Census.flex_guarantee fill pad v room (by decide) (one_mul L).symm independent
    (stable J T) fixed parse uniformKey limit (audit C k A S _) (flex_match J T K)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

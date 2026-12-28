module

public import Proofs.BeeKEM.Security.FocusUse
public import Proofs.BeeKEM.Security.FocusMenu
public import Proofs.BeeKEM.Security.FocusFinite
public import Proofs.BeeKEM.Security.ConcreteGame
public import Proofs.BeeKEM.Security.ConcreteTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Focus

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Lottery

variable {P : Suite} {n m q h k L d M : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

def Safe (ok : Checks m q) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (S : Sources P Unit) (A : Derived.Tagged P n m q)
    (k : Nat) : Prop :=
  ∃ use : (Slot q → P.PK) → Access m, (∀ t, Public.Reads (use t) (A t)) ∧
    Selective (generate m q h hh K e) f (fun x ↦ A (Derived.tags x)) k ok
      (fun x ↦ use (Derived.tags x)) (draws S m q h)

theorem safe_of_all {ok : Checks m q} {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} {S : Sources P Unit} {A : Derived.Tagged P n m q}
    (full : ∀ᵐ x ∂draws S m q h, ∀ i y,
      let D := generate m q h hh K e
      let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
      Screen.Accept k (i : Slot q).val t → ok i t = true) :
    Safe ok hh K e f S A k := by
  refine ⟨fun _ _ _ ↦ True, fun _ ↦ Public.Reads.all _, ?_⟩
  exact full.mono fun _ hx i y u c _ ask up sc ↦ hx i y ⟨sc,⟨u,c,ask⟩,u,up⟩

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

theorem Safe.gap_zero {ok : Checks m q} {f : Transform (Draw P m q h) n}
    {A : Derived.Tagged P n m q} (safe : Safe ok hh K e f S A k) :
    gap hh ok K e f S A k = 0 := by
  obtain ⟨use,reads,covered⟩ := safe
  exact rest_zero _ _ _ _ _ _ _ (fun _ ↦ reads _) covered

variable {J : Tables m q k L M} {B : Nat} (positive : 0 < M) (size : L = M * B)
    (good : Sound J)

include v room independent fixed positive size good

section Raw

variable {A : Player P n m} (limit : Game.QueryBound A (q+1))

include limit in
theorem raw_guarantee
    (safe : Safe (checks J) hh K e Data.unchanged S (fun _ ↦ A) k) :
    let D := grouped (rawSet J hh e fill A pad)
    let R := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (2 * (((q+1)*B : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D R) ε := by
  intro D R
  have le := raw_bound fill pad v room positive size independent
    limit (good.covered hh K e _ S _ (fun _ ↦ limit) room)
  rw [Raw.oneBound_eq D R v.pair]
  apply raw_result v fixed room.le limit
  dsimp only at le
  rw [safe.gap_zero, abs_zero, zero_add] at le
  exact le

end Raw

section Flex

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))

include parse limit uniformKey in
theorem flex_guarantee
    (safe : Safe (checks J) hh K e (Derived.transform enc decode) S A k) :
    let D := grouped (flexSet J hh enc fill A pad)
    let R := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (2 * (((q+1)*B : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D R) ε := by
  intro D R
  have le := flex_bound fill pad v room positive size independent
    parse limit (good.covered hh K e _ S _ limit room) uniformKey
  rw [Flex.oneBound_eq D R v.pair]
  apply flex_result v fixed room.le limit
  dsimp only at le
  rw [safe.gap_zero, abs_zero, zero_add] at le
  exact le

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Focus

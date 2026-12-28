module

public import Proofs.BeeKEM.Security.CommonMenu
public import Proofs.BeeKEM.Security.CommonConcrete

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

def fullMenu (m q : Nat) : Menu m q 1 where
  mask _ := ⟨fun _ ↦ true,fun _ ↦ true⟩
  fallback := 0

def whole (m q k : Nat) : Design m q k 1 1 := (fullMenu m q).design k (all m)

theorem whole_sound (m q k : Nat) : Sound (whole m q k) (fun _ _ ↦ True) := by
  constructor
  · intro r t yes i a c _ _ _
    rfl
  · exact ((fullMenu m q).sound k (all m)).enough

theorem no_snapshot {U Ω T R : Type} (G : Game U Ω T R)
    {A : Game.Player U R} (never : NeverCompromise A)
    (k : Nat) (w : Nat → Bool) (ω : Ω) (x : U) (s : View) :
    Query.compromise x s ∉ (G.run A k w ω).log := by
  have absent (j : Nat) (st : T) (a : Strategy U R) (ok : NoCompromise a) :
      Query.compromise x s ∉ (G.execute k ω w j st a).log := by
    induction a generalizing j st with
    | stop => exact fun h ↦ by contradiction
    | ask r next ih =>
      intro leak
      rcases List.mem_cons.mp leak with head | tail
      · cases r with
        | compromise u => exact ok.1 u rfl
        | _ => contradiction
      · exact ih _ _ _ (ok.2 _) tail
  exact absent 0 _ _ (never (G.init k ω).2)

theorem whole_ok {t : Transcript (User m)} (none : ∀ x s, Query.compromise x s ∉ t.log) :
    (whole m q k).ok t = true := by
  refine ((fullMenu m q).chosen_iff k (all m) t).mpr ⟨0,?_,?_,?_⟩
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · exact fun x s leak ↦ (none x s leak).elim

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

theorem no_miss {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} {S : Sources P Unit} {A : Derived.Tagged P n m q}
    (never : ∀ t, NeverCompromise (A t)) (b : Bool) :
    Residual.missed (whole m q k).ok hh K e f S A k b = 0 := by
  apply Residual.missed_eq_zero
  refine ae_of_all _ fun x y _ ↦ ?_
  let D := generate m q h hh K e
  exact whole_ok (no_snapshot (D.derived f).game (never (Derived.tags x)) k (fun _ ↦ b) (x,y))

open AllowedTargets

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

include v room independent fixed

theorem raw_never {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (never : NeverCompromise A) :
    let J := whole m q k
    let D := combine (rawSet J hh e fill A pad)
    let R := Plain.supply S n m q h
    OriginalResult q hh K e S A k
      (2 * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D R) ε := by
  simpa only [Nat.cast_one, mul_one] using
    raw_of_zero (B := 1) (hh := hh) (e := e) fill pad v room independent fixed
      (by decide) rfl (whole_sound m q k) limit (Public.Reads.all A)
      (no_miss (A := fun _ ↦ A) (fun _ ↦ never) false)

theorem flex_never {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (never : ∀ t, NeverCompromise (A t)) :
    let J := whole m q k
    let D := combine (flexSet J hh enc fill A pad)
    let R := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (2 * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D R) ε := by
  simpa only [Nat.cast_one, mul_one] using
    flex_of_zero (B := 1) (hh := hh) (e := e) fill pad v room independent fixed
      (by decide) rfl (whole_sound m q k) parse limit uniformKey
      (fun _ ↦ Public.Reads.all _) (no_miss never false)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common

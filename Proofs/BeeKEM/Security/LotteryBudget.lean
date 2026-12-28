module

public import Proofs.BeeKEM.Security.LotteryClear
public import Proofs.BeeKEM.Security.LotteryFinite
public import Proofs.BeeKEM.Security.CoverBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M : Nat}

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit) (A : Derived.Tagged P n m q) (k : Nat)

theorem gap_congr {ok other : Residual.Rule m}
    (same : ∀ b, ∀ᵐ x ∂draws S m q h, ∀ y,
      let D := generate m q h hh K e
      let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ b) (x,y))
      Game.Accept k true t → ok t = other t) :
    Residual.gap ok hh K e f S A k = Residual.gap other hh K e f S A k := by
  let D := generate m q h hh K e
  have fst : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
    measurePreserving_fst
  unfold Residual.gap
  apply congrArg diff
  funext b
  refine measureReal_congr ((fst.quasiMeasurePreserving.ae (same b)).mono fun w agree ↦ ?_)
  let tr := Public.visible ((D.derived f).game.run (A (Derived.tags w.1)) k (fun _ ↦ b) w)
  change Residual.outside ok k tr ↔ Residual.outside other k tr
  exact and_congr_right fun sc ↦ by rw [show ok tr = other tr from agree w.2 sc]

theorem gap_eq (few : ∀ b, Cover.Small hh K e f S A k d b) :
    Residual.gap (guess m q d k).ok hh K e f S A k =
      Residual.gap (clear q k) hh K e f S A k := by
  refine gap_congr hh K e f S A k fun b ↦ (few b).mono fun x hx y ↦ ?_
  intro D t _
  have eq : sparse d k (places m q) t = true := (sparse_iff ..).mpr (hx y)
  change (clear q k t && sparse d k (places m q) t) = _
  rw [eq, Bool.and_true]

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {hh K e S} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include v room independent

theorem raw_budget {B : Player P n m} (limit : Game.QueryBound B (q+1)) :
    let J := guess m q (q-1) k
    let D := grouped (rawSet J hh e fill B pad)
    let R := Plain.supply S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) B k ≤
      |Residual.gap (q := q) (clear q k) hh K e Data.unchanged S (fun _ ↦ B) k| +
      2 * (((q+1)*2^(q-1) : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Raw.testH D R)| + |diff (Raw.testE D R)| + |diff (Raw.testOut D R)|) := by
  intro J D R
  rw [← gap_eq (q := q) hh K e Data.unchanged S (fun _ ↦ B) k
    (Cover.small hh K e Data.unchanged S (fun _ ↦ B) k (fun _ ↦ limit))]
  exact raw_bound fill pad v room (positive m q) (factor m q (q-1)) independent limit
    ((sound m q (q-1) k).covered hh K e _ S _ (fun _ ↦ limit) room)

theorem flex_budget {B : Derived.Tagged P n m q} {enc : P.DK → Bits n} {decode : Bits n → P.SK}
    (parse : Function.LeftInverse decode e) (limit : ∀ a, Game.QueryBound (B a) (q+1))
    (uniformKey : MeasurePreserving enc S.keys (uniform n)) :
    let J := guess m q (q-1) k
    let D := grouped (flexSet J hh enc fill B pad)
    let R := Plain.supply S n m q h
    Derived.ki hh K e enc decode S B k ≤
      |Residual.gap (clear q k) hh K e (Derived.transform enc decode) S B k| +
      2 * (((q+1)*2^(q-1) : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Flex.testH D R)| + |diff (Flex.testE D R)|) := by
  intro J D R
  rw [← gap_eq hh K e (Derived.transform enc decode) S B k
    (Cover.small hh K e _ S B k limit)]
  exact flex_bound fill pad v room (positive m q) (factor m q (q-1)) independent parse limit
    ((sound m q (q-1) k).covered hh K e _ S B limit room) uniformKey

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

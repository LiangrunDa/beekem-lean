module

public import Proofs.BeeKEM.Security.CoverRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Cover

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L d : Nat}

open Neighborhood (Coord)
open Residual (requiredScreen)

variable (T : CoveringArray.Table (Coord m q) L) (pos : 0 < L)
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit) (A : Derived.Tagged P n m q) (k : Nat)

def Small (d : Nat) (b : Bool) : Prop :=
  ∀ᵐ x ∂draws S m q h, ∀ y,
    let D := generate m q h hh K e
    let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ b) (x,y))
    ∀ i : Slot q, Screen.Accept k i.val t → (touched i t.log).card ≤ d

theorem small (limit : ∀ a, Game.QueryBound (A a) (q+1)) :
    ∀ b, Small hh K e f S A k (q-1) b := by
  intro b
  refine ae_of_all _ fun x y ↦ ?_
  intro D t i score
  obtain ⟨u,c,ask⟩ := score.2.1
  obtain ⟨v,up⟩ := score.2.2
  have marked := count_marked i t.log u v c ask up
  have le : t.log.length ≤ q+1 :=
    (limit (Derived.tags x)).length (D.derived f).game k (fun _ ↦ b) (x,y)
  omega

noncomputable def short : ℝ :=
  diff (PastLog.rate q k (generate m q h hh K e) f (fun x ↦ A (Derived.tags x)) (draws S m q h))

theorem gap_eq (array : CoveringArray.Covers d T) (few : ∀ b, Small hh K e f S A k d b) :
    Residual.gap (requiredScreen (menu T pos) k) hh K e f S A k = short hh K e f S A k := by
  let D := generate m q h hh K e
  have fst : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
    measurePreserving_fst
  simp only [short, PastLog.rate_eq, Residual.gap]
  apply congrArg diff
  funext b
  refine measureReal_congr ((fst.quasiMeasurePreserving.ae (few b)).mono fun w fewW ↦ ?_)
  let tr := Public.visible ((D.derived f).game.run (A (Derived.tags w.1)) k (fun _ ↦ b) w)
  change Residual.outside (requiredScreen (menu T pos) k) k tr ↔
    Residual.outside (Residual.timely q k) k tr
  rw [Residual.outside, Residual.outside, screen pos tr array (fewW w.2)]

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {T hh K e S k} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (array : CoveringArray.Covers (q-1) T)

include v room independent array

theorem raw_bound {B : Player P n m} (limit : Game.QueryBound B (q+1)) :
    let C := menu T pos
    let D := grouped (Residual.rawSet (C.byRequired k) (requiredScreen C k) hh e fill k B pad)
    let R := Plain.supply S n m q h
    (generate m q h hh K e).controller.source.game.ki (law (draws S m q h) (uniform n)) B k ≤
      |short (q := q) hh K e Data.unchanged S (fun _ ↦ B) k| +
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Raw.testH D R)| + |diff (Raw.testE D R)| + |diff (Raw.testOut D R)|) := by
  intro C D R
  have same := gap_eq T pos hh K e Data.unchanged S (fun _ ↦ B) k array
    (small hh K e Data.unchanged S (fun _ ↦ B) k (fun _ ↦ limit))
  rw [← same]
  exact Residual.raw_bound fill pad v room independent limit
    (Residual.covered_required hh K e _ C k S _ (fun _ ↦ limit) room)

theorem flex_bound {B : Derived.Tagged P n m q} {enc : P.DK → Bits n} {decode : Bits n → P.SK}
    (parse : Function.LeftInverse decode e) (limit : ∀ a, Game.QueryBound (B a) (q+1))
    (uniformKey : MeasurePreserving enc S.keys (uniform n)) :
    let C := menu T pos
    let D := grouped (Residual.flexSet (C.byRequired k) (requiredScreen C k) hh enc fill k B pad)
    let R := Plain.supply S n m q h
    Derived.ki hh K e enc decode S B k ≤
      |short hh K e (Derived.transform enc decode) S B k| +
      2 * (((q+1)*L : Nat) : ℝ) * ((q+1 : Nat) : ℝ) * h *
        (|diff (Flex.testH D R)| + |diff (Flex.testE D R)|) := by
  intro C D R
  have same := gap_eq T pos hh K e (Derived.transform enc decode) S B k array
    (small hh K e _ S B k limit)
  rw [← same]
  exact Residual.flex_bound fill pad v room independent parse limit
    (Residual.covered_required hh K e _ C k S B limit room) uniformKey

end Proofs.BeeKEM.Security.Live.Wide.Select.Cover

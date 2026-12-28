module

public import Proofs.BeeKEM.Security.LiveAllowedSchedule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.AllowedTargets.Table

open MeasureTheory IdealSecret SingleChallenge Batch.Path Wide

variable {P : Suite} {n m q h B L : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] [Countable P.PK] [Countable P.SK] [Countable P.DK]
    [Countable P.Coins] [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {hh : 0 < h} {K : Keys P} {S : Sources P Unit} {e : P.SK ↪ Bits n} {k : Nat}
    (J : Table q B L) (fill : P.SK) (pad : Bits n) (v : Two.Consistent S K)
    (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

section Plain

variable {A : Player P n m} (queries : Game.QueryBound A (q+1))
    (scope : Plain.Scope (q := q) hh K e S A k)
    (ok : J.Scores (generate m q h hh K e) Data.unchanged (fun _ ↦ A) k)

include v room independent queries scope ok

theorem plain_signed :
    let D := J.cells (Plain.programs hh e fill k A pad)
    let R := Plain.supply S n m q h
    diff (Plain.rate (q := q) hh K e S A k) = 2 * (B : ℝ) * L * h *
      (diff (Raw.testH D R) + diff (Raw.testE D R) + diff (Raw.testOut D R)) := by
  intro D R
  let p := fun i ↦ Plain.prob hh e fill k A pad (J.index i) S
  have last (i : Fin B) : diff (p i L) = 0 := by
    have same : p i L = p i (q+1) := by
      funext b
      simp only [p, Plain.prob, Plain.full, min_eq_right (Nat.succ_le_of_lt (J.early i)),
        min_eq_right (Nat.succ_le_of_lt (J.index i).isLt)]
    rw [same]
    exact Plain.last hh e fill k A pad _ S queries
  rw [Plain.start fill pad v queries room scope]
  refine (J.reduce _ _ _ _ _ (fun i ↦ Plain.prob hh e fill k A pad i S 0)
    (fun i ↦ Plain.slice_eq fill pad i v queries room scope) ok).trans ?_
  exact AllowedTargets.signed (J.trim (Plain.programs hh e fill k A pad)) R p independent
    (fun i j ↦ Plain.aligned hh e fill k A pad (J.index i) (Fin.castLE J.fits j))
    (fun i j ↦ Plain.row_step hh e fill k A pad (J.index i) v (Fin.castLE J.fits j)) last

theorem plain_bound :
    let D := J.cells (Plain.programs hh e fill k A pad)
    let R := Plain.supply S n m q h
    (generate m q h hh K e).controller.source.game.ki
        (law (draws S m q h) (uniform n)) A k ≤
      2 * (B : ℝ) * L * h * (|diff (Raw.testH D R)| + |diff (Raw.testE D R)| +
        |diff (Raw.testOut D R)|) := by
  intro D R
  change |diff (Plain.rate (q := q) hh K e S A k)| ≤ _
  rw [J.plain_signed fill pad v room independent queries scope ok, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (B : ℝ) * L * h)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

end Plain

section Derived

variable {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (scope : Wide.Later.Scope hh K e enc decode S A k)
    (ok : J.Scores (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) k)

include v room independent queries parse uniformKey scope ok

theorem export_signed :
    let D := J.cells (Wide.Later.programs hh fill k A enc pad)
    let R := Varying.supply S n m q h
    diff (Derived.rate hh K e enc decode S A k) = 2 * (B : ℝ) * L * h *
      (diff (Flex.testH D R) + diff (Flex.testE D R)) := by
  intro D R
  let p := fun i ↦ Wide.Later.prob hh fill k A enc pad (J.index i) S
  have last (i : Fin B) : diff (p i L) = 0 := by
    have same : p i L = p i (q+1) := by
      funext b
      simp only [p, Wide.Later.prob, Wide.Later.full,
        min_eq_right (Nat.succ_le_of_lt (J.early i)),
        min_eq_right (Nat.succ_le_of_lt (J.index i).isLt)]
    rw [same]
    exact Wide.Later.last hh fill k A enc pad _ S uniformKey queries
  rw [Wide.Later.start fill pad parse v queries room scope]
  refine (J.reduce _ _ _ _ _ (fun i ↦ Wide.Later.prob hh fill k A enc pad i S 0)
    (fun i ↦ Wide.Later.slice_eq fill pad i parse v queries room scope) ok).trans ?_
  exact AllowedTargets.derived_signed (J.trim (Wide.Later.programs hh fill k A enc pad)) R p
    independent (fun i j ↦ Wide.Later.row_step hh fill k A enc pad (J.index i) v
      (Fin.castLE J.fits j)) last

theorem export_bound :
    let D := J.cells (Wide.Later.programs hh fill k A enc pad)
    let R := Varying.supply S n m q h
    Derived.ki hh K e enc decode S A k ≤
      2 * (B : ℝ) * L * h * (|diff (Flex.testH D R)| + |diff (Flex.testE D R)|) := by
  intro D R
  rw [Derived.ki, J.export_signed fill pad v room independent queries parse uniformKey scope ok,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (B : ℝ) * L * h)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

end Derived

end Proofs.BeeKEM.Security.Live.AllowedTargets.Table

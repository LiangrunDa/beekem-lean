module

public import Proofs.BeeKEM.Security.CommonPackMiss
public import Proofs.BeeKEM.Security.CommonPackFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

namespace Block

open Phase (Bounds rawDelta flexDelta)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable (D : Block m q B) (k : Nat) {hh : 0 < h} {K : Keys P} {S : Sources P Unit}
    {e : P.SK ↪ Bits n} (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

local notation "G" => generate m q h hh K e

theorem audit (A : Derived.Tagged P n m q) (f : Transform (Draw P m q h) n)
    {a d c : ℝ} (main : a = Residual.gap (D.design k).ok hh K e f S A k + d)
    (probe : diff (Mass.coverage (D.design k) (Mass.any m) hh K e f S A) = c) :
    Bounds a d c (D.error k G f A S) (D.missed k G f A S) := by
  let R : Route.Branch P m q h Unit := fun _ ↦ ()
  let J := fun _ : Unit ↦ D.design k
  have both := Phase.directional R J (Mass.any m) G f A S Mass.admits_any
  rw [D.missed_eq k G f A S] at both
  rw [main, ← probe]
  refine ⟨?_,?_,?_⟩
  · rw [add_sub_cancel_right]
    exact (Route.gap_le R J f A S hh K e).trans_eq (D.risk_eq k G f A S)
  · rw [add_comm _ d, ← sub_sub, sub_self, zero_sub]
    exact both.1
  · rw [add_sub_cancel_right]
    exact both.2

include v room independent

theorem raw_bounds {A : Player P n m} (limit : Game.QueryBound A (q+1))
    (reads : Public.Reads (fun u c ↦ D.use u c = true) A) :
    let cost := fun b ↦ 2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
      rawDelta (Plain.supply S n m q h) (D.original hh fill k pad e A b)
    Bounds (diff (Plain.rate (q := q) hh K e S A k)) (cost false) (cost true)
      (D.error k G Data.unchanged (fun _ ↦ A) S)
      (D.missed k G Data.unchanged (fun _ ↦ A) S) := by
  apply D.audit k (fun _ ↦ A) Data.unchanged
  · exact raw_signed (D.strong k).sound _ fill pad v room (by decide) (one_mul B).symm
      independent limit reads (D.conforms hh _ fill k _ pad e)
  · exact raw_coverage (D.strong k) _ fill pad v room (by decide) (one_mul B).symm
      independent limit reads (D.census hh _ fill k _ pad e)

theorem flex_bounds {A : Derived.Tagged P n m q} {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (reads : ∀ t, Public.Reads (fun u c ↦ D.use u c = true) (A t)) :
    let cost := fun b ↦ 2 * (B : ℝ) * ((q+1 : Nat) : ℝ) * h *
      flexDelta (Plain.supply S n m q h) (D.exported hh fill k pad e enc A b)
    Bounds (diff (Derived.rate hh K e enc decode S A k)) (cost false) (cost true)
      (D.error k G (Derived.transform enc decode) A S)
      (D.missed k G (Derived.transform enc decode) A S) := by
  apply D.audit k A (Derived.transform enc decode)
  · exact flex_signed (D.strong k).sound _ fill pad v room (by decide) (one_mul B).symm
      independent parse limit reads uniformKey (D.conforms hh _ fill k _ pad e)
  · exact flex_coverage (D.strong k) _ fill pad v room (by decide) (one_mul B).symm
      independent parse limit reads uniformKey (D.census hh _ fill k _ pad e)

end Block

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

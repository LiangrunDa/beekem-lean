module

public import Proofs.BeeKEM.Security.LotteryCostHonestFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest

open MeasureTheory IdealSecret Position Batch.Path
open Meter.Actor (Tagged select)

variable {Ω σ : Type} {P : Suite} {n m q h l : Nat}

theorem full (y : Prefix (Bits n) l) : block (uniform n) l {y} ≠ 0 := by
  rw [block, Measure.pi_singleton]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [uniform_singleton]
  rw [one_div]
  exact ENNReal.inv_ne_zero.mpr (by finiteness)

theorem zero_iff [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (test : Ω → Prefix (Bits n) l → Prop) :
    (μ.prod (block (uniform n) l)).real {z | test z.1 z.2} = 0 ↔
      ∀ᵐ x ∂μ, ∀ y, ¬ test x y := by
  rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem,
    Measure.ae_prod_iff_ae_ae (Set.to_countable _).measurableSet]
  exact Filter.eventually_congr <| Filter.Eventually.of_forall fun x ↦ by
    rw [ae_iff_of_countable]
    exact ⟨fun h y ↦ h y (full y), fun h y _ ↦ h y⟩

theorem complete {X : Type} (y : Prefix X l) (a : X) :
    restrict l (Position.extend y a) = y := by
  funext i
  simp [restrict, Position.extend, i.property]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] [Countable P.PK] [Countable P.SK] [Countable P.DK]
    [Countable P.Coins] [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable {K : Keys P} {e : P.SK ↪ Bits n} {f : Transform (Draw P m q h) n}
    (hh : 0 < h) (fill : P.SK) (g : MapKey P n) (pad : Bits n)
    (A : Tagged P m n q σ) (k : Nat)
    (S : Sources P Unit) (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (go : Matches g e f)

include v room go

theorem record_zero_iff (w : Nat → Bool) (test : Transcript (User m) → Prop) :
    ((draws S m q h).prod (block (uniform n) (q+1))).real
      {z | test (transcript hh fill g pad A k z.1 z.2 (restrict (q+1) w)).value} = 0 ↔
    ∀ᵐ x ∂draws S m q h, ∀ y, ¬ test (Public.visible
      (((generate m q h hh K e).derived f).game.run (select A (Derived.tags x)) k w (x,y))) := by
  rw [zero_iff _ (fun x y ↦ test (transcript hh fill g pad A k x y (restrict (q+1) w)).value)]
  refine Filter.eventually_congr <| (valid S m q h v).mono fun x vx ↦ ?_
  constructor
  · intro ok y
    rw [← record_eq hh fill g pad A k vx room go y w]
    exact ok _
  · intro ok y
    specialize ok (Position.extend y pad)
    rw [← record_eq hh fill g pad A k vx room go _ w, complete] at ok
    exact ok

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest

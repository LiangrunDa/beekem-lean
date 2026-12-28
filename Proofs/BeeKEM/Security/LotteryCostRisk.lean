module

public import Proofs.BeeKEM.Security.LotteryCostFiniteCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest

open MeasureTheory IdealSecret Position Batch.Path
open Meter.Actor (Tagged select)

variable {σ : Type} {P : Suite} {n m q h : Nat}
    (hh : 0 < h) (fill : P.SK) (g : MapKey P n) (pad : Bits n)
    (A : Tagged P m n q σ) (k : Nat)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (S : Sources P Unit)

noncomputable def risk (T : Check) (b : Bool) : ℝ :=
  ((draws S m q h).prod (block (uniform n) (q+1))).real
    {z | (monitor hh fill g pad A k b T z.1 z.2).value = true}

theorem risk_nonneg (T : Check) (b : Bool) : 0 ≤ risk hh fill g pad A k S T b :=
  measureReal_nonneg

theorem risk_eq (T : Check) (b : Bool) : risk hh fill g pad A k S T b =
    ((draws S m q h).prod (block (uniform n) (q+1))).real
      {z | failed q k (transcript hh fill g pad A k z.1 z.2 (fun _ ↦ b)).value T} := by
  simp only [risk, monitor_iff]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {K : Keys P} {e : P.SK ↪ Bits n} {f : Transform (Draw P m q h) n}
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h) (go : Matches g e f)

include v room go

theorem risk_uncovered (b : Bool) : risk hh fill g pad A k S .uncovered b =
    Residual.missed (clear q k) hh K e f S (select A) k b := by
  simp only [risk, monitor_uncovered]
  exact law hh fill g pad A k S v room go b

theorem risk_zero_iff (T : Check) (b : Bool) : risk hh fill g pad A k S T b = 0 ↔
    ∀ᵐ x ∂draws S m q h, ∀ y, ¬ failed q k (Public.visible
      (((generate m q h hh K e).derived f).game.run
        (select A (Derived.tags x)) k (fun _ ↦ b) (x,y))) T := by
  rw [risk_eq]
  exact record_zero_iff hh fill g pad A k S v room go (fun _ ↦ b) (fun t ↦ failed q k t T)

theorem risk_few (d : Nat) (b : Bool) : risk hh fill g pad A k S (.overflow d) b = 0 ↔
    Pins.Small hh K e f S (select A) k d b := by
  rw [risk_zero_iff hh fill g pad A k S v room go]
  simp only [overflow_iff, Pins.Small]

theorem missed_split (d : Nat) (b : Bool) :
    Residual.missed (Pins.guess m q d k).ok hh K e f S (select A) k b =
      risk hh fill g pad A k S .uncovered b + risk hh fill g pad A k S (.overflow d) b := by
  let tr := fun z : Draw P m q h × Prefix (Bits n) (q+1) ↦
    (transcript hh fill g pad A k z.1 z.2 (fun _ ↦ b)).value
  let U := {z | failed q k (tr z) .uncovered}
  let O := {z | failed q k (tr z) (.overflow d)}
  have dis : Disjoint U O := Set.disjoint_left.mpr fun _ a b ↦
    (by decide : true ≠ false) (b.1.symm.trans a.2)
  have eq := record_law hh fill g pad A k S v room go (fun _ ↦ b)
    (Residual.outside (Pins.guess m q d k).ok k)
  refine eq.symm.trans ?_
  rw [risk_eq, risk_eq, ← measureReal_union dis (Set.to_countable O).measurableSet]
  exact congrArg (Measure.real _) (Set.ext fun z ↦ split_failure q k d (tr z))

theorem gap_split (d : Nat) :
    Residual.gap (Pins.guess m q d k).ok hh K e f S (select A) k =
      diff (risk hh fill g pad A k S .uncovered) +
      diff (risk hh fill g pad A k S (.overflow d)) := by
  change diff (Residual.missed (Pins.guess m q d k).ok hh K e f S (select A) k) = _
  unfold diff
  rw [missed_split hh fill g pad A k S v room go d, missed_split hh fill g pad A k S v room go d]
  ring

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest

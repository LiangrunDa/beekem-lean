module

public import Proofs.BeeKEM.Security.CommonMassRate
public import Proofs.BeeKEM.Security.CommonWeight

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

variable {J : Design m q k L M} {p : Residual.Rule m}
    {use : User m → Nat → Prop} (good : Strong J p use)

section Events

variable {Ω : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (μ : Measure Ω) [IsProbabilityMeasure μ]

include good in
theorem weight (limit : ∀ x, Game.QueryBound (B x) (q+1)) (b : Bool) :
    ∑ r, (law μ (uniform n)).real
      (Position.stage (D.derivedView f (fun x ↦ track (B x)) k) (probe J p r).Accept (cut q b)) =
      M * hit J.ok p D f B k μ b := by
  let T := D.derivedView f (fun x ↦ track (B x)) k
  let E := Position.stage T (Hit J.ok p) (cut q b)
  let ν := law μ (uniform n)
  let replay := fun w : Coins Ω (Bits n) ↦ (T w.1).eval (ReadTree.cut (cut q b) w.2)
  rw [hit, endpoint D f _ _ _ _ (fun x ↦ queries (limit x)) b]
  refine Lottery.measure_sum ν E _ (fun w ↦ J.choose (replay w))
    (Position.stage_past _ _ _).measurableSet (fun _ ↦ (Position.stage_past _ _ _).measurableSet)
    ?_ ?_
  · intro w hw
    exact good.count _ hw.1.1 hw.1.2 hw.2
  · intro w r
    exact probe_iff J p r (replay w)

end Events

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable {hh : 0 < h} {K : Keys P}
    {e : P.SK ↪ Bits n} {S : Sources P Unit}
    {f : Transform (Draw P m q h) n} {g : MapKey P n}
    {A : Derived.Tagged P n m q}
    (fill : P.SK) (pad : Bits n) (go : Matches g e f)
    (v : Two.Consistent S K)
    (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (room : Nat.clog 2 (q+2) < h)

include good limit room in
theorem Strong.covered (r : Fin L) : Covered (probe J p r) hh K e f S A k := by
  refine ae_of_all _ fun x y score ↦ ?_
  let D := generate m q h hh K e
  let B := A (Derived.tags x)
  let T := Public.visible ((D.derived f).game.run B k (fun _ ↦ false) (x,y))
  have log := Timing.actual_derived D k (x,y) (fun _ ↦ false) B f
  obtain ⟨roster,free⟩ := good.enough r T log score
  have src := sources_of_roster (J.mask r) hh K e f k x y _ B (limit _) room roster
  exact ⟨passed_of_sources _ hh K e f k x y _ B (limit _) room src,
    listed_of_wallet _ hh K e f k x y _ B (limit _) free⟩

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

noncomputable def coverage (J : Design m q k L M) (p : Residual.Rule m) (hh : 0 < h)
    (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) (S : Sources P Unit)
    (A : Derived.Tagged P n m q) : Bool → ℝ :=
  hit J.ok p (generate m q h hh K e) f (fun x ↦ A (Derived.tags x)) k (draws S m q h)

noncomputable def risk (J : Design m q k L M) (p : Residual.Rule m) (hh : 0 < h)
    (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) (S : Sources P Unit)
    (A : Derived.Tagged P n m q) : ℝ :=
  penalty J.ok p (generate m q h hh K e) f (fun x ↦ A (Derived.tags x)) k (draws S m q h)

include good in
theorem gap_le :
    |Residual.gap (q := q) J.ok hh K e f S A k| ≤
      risk J p hh K e f S A + |diff (coverage J p hh K e f S A)| :=
  transfer _ _ _ _ _ _ _ good.permits

include go good v limit room in
theorem weighted :
    (M : ℝ) * diff (coverage J p hh K e f S A) =
      ∑ r : Fin L, diff (prob (probe J p r) hh g fill k (tracked A) pad S 0) := by
  let D := generate m q h hh K e
  let B := fun x : Draw P m q h ↦ A (Derived.tags x)
  have eq (b : Bool) := weight good D f B (draws S m q h) (fun _ ↦ limit _) b
  have bound : ∀ t, Game.QueryBound (tracked A t) (q+1) := fun t ↦ queries (limit t)
  have bridge (b : Bool) :
      ∑ r : Fin L, prob (probe J p r) hh g fill k (tracked A) pad S 0 b =
      M * coverage J p hh K e f S A b := by
    unfold coverage
    rw [← eq b]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact (start fill pad go v bound room (good.covered bound room r) (guess J p r) b).symm
  simp only [diff, Finset.sum_sub_distrib, bridge, mul_sub]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass

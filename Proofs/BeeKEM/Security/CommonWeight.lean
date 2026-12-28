module

public import Proofs.BeeKEM.Security.CommonDesign
public import Proofs.BeeKEM.Security.CommonEnd
public import Proofs.BeeKEM.Security.CommonRate
public import Proofs.BeeKEM.Security.ResidualFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable {J : Design m q k L M} {hh : 0 < h} {K : Keys P}
    {e : P.SK ↪ Bits n} {S : Sources P Unit}
    {f : Transform (Draw P m q h) n} {g : MapKey P n}
    {A : Derived.Tagged P n m q} {use : User m → Nat → Prop}
    (fill : P.SK) (pad : Bits n) (go : Matches g e f)
    (good : Sound J use) (v : Two.Consistent S K)
    (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (room : Nat.clog 2 (q+2) < h)

include good limit room in
theorem Sound.covered (r : Fin L) : Covered (cell J r) hh K e f S A k := by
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

include go good v limit room in
theorem weighted :
    let D := generate m q h hh K e
    (M : ℝ) * (diff (fun b ↦ (law (draws S m q h) (uniform n)).real
      (D.derivedEvent f (fun x ↦ A (Derived.tags x)) k b)) -
      Residual.gap (q := q) J.ok hh K e f S A k) =
      ∑ r : Fin L, diff (prob (cell J r) hh g fill k A pad S 0) := by
  intro D
  let B := fun x : Draw P m q h ↦ A (Derived.tags x)
  have eq (b : Bool) := weight J D f B (draws S m q h) (fun _ ↦ limit _) b
  have bridge (b : Bool) :
      ∑ r : Fin L, prob (cell J r) hh g fill k A pad S 0 b =
      M * ((law (draws S m q h) (uniform n)).real (D.derivedEvent f B k b) -
        Residual.rate J.ok D f B k (draws S m q h) b) := by
    rw [← eq b]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact (start fill pad go v limit room (good.covered limit room r) (guess J r) b).symm
  rw [Residual.gap, diff, diff]
  simp only [diff, Finset.sum_sub_distrib, bridge, B, D]
  ring

end Proofs.BeeKEM.Security.Live.Wide.Select.Common

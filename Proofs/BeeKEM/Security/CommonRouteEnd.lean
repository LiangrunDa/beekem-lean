module

public import Proofs.BeeKEM.Security.CommonRouteStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable (R : Branch P m q h X) (F : X → Component m q)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n)

def finalEvent (b : Bool) : Set (Draw P m q h × FlexBits.World n q h) :=
  {w | w ∈ lastEvent (F (R w.1)) hh g fill k A pad b}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem finish (b : Bool) :
    rate R F hh g fill k A pad S (q+1) b = ((draws S m q h).prod
      (FlexBits.worlds n q h)).real (finalEvent R F hh g fill k A pad b) := by
  let E := finalEvent R F hh g fill k A pad b
  have pre : wrap R F hh g fill k A pad (q+1) b =
      (fun w : Plain.Reserve P n m q h ↦ (w.1.1.1, w.2, w.1.1.2)) ⁻¹' E := by
    rfl
  rw [rate, pre]
  exact (Plain.project_last S n m q h).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

theorem last (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (required : ∀ᵐ x ∂draws S m q h, ∃ use, Includes (F (R x)) use ∧
      Public.Reads use (A (Derived.tags x))) :
    diff (rate R F hh g fill k A pad S (q+1)) = 0 := by
  rw [diff, finish, finish, sub_eq_zero, measureReal_def, measureReal_def]
  apply congrArg ENNReal.toReal
  rw [Measure.prod_apply (Set.to_countable (finalEvent R F hh g fill k A pad true)).measurableSet,
    Measure.prod_apply (Set.to_countable (finalEvent R F hh g fill k A pad false)).measurableSet]
  apply lintegral_congr_ae
  filter_upwards [required] with x hx
  obtain ⟨use,inc,read⟩ := hx
  exact last_at (F (R x)) hh g fill k (fun _ ↦ A (Derived.tags x)) pad inc
    (fun _ ↦ read) (fun _ ↦ limit _) x

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

module

public import Proofs.BeeKEM.Security.LivePossible
public import Proofs.BeeKEM.Security.CommonAutoFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable (C : X → Menu m q L) (k : Nat)
    (mark : Starts P m q) (B : Observers P n m q X)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q)

def omitted (x : Draw P m q h) (u : Transcript (User m)) : Prop :=
  Game.Accept k true u ∧ ¬ offers C (all m) k mark B D f A x u

def scoring : Set (Coins (Draw P m q h) (Bits n)) :=
  D.idealSet f (fun x ↦ A (Derived.tags x)) k (omitted C k mark B D f A)

theorem possible_eq :
    D.possible f (fun x ↦ A (Derived.tags x)) k (omitted C k mark B D f A) =
      {x | ¬ covered C (all m) k mark B D f A x} := by
  ext x
  simp only [Data.possible, Data.idealSet, omitted, covered, Set.mem_ofPred_eq,
    not_forall, exists_prop]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable (S : Sources P Unit)

theorem omitted_bound {d : Nat}
    (limit : ∀ᵐ x ∂draws S m q h, Public.Branching (A (Derived.tags x)) d) :
    draws S m q h {x | ¬ covered C (all m) k mark B D f A x} ≤
      d * law (draws S m q h) (uniform n) (scoring C k mark B D f A) := by
  rw [← possible_eq]
  exact D.measure_possible_of_fan _ _ _ _ _ limit

theorem error_le {d : Nat}
    (limit : ∀ᵐ x ∂draws S m q h, Public.Branching (A (Derived.tags x)) d) :
    error C k mark B D f A S ≤
      d * (law (draws S m q h) (uniform n)).real (scoring C k mark B D f A) := by
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (measure_ne_top _ _))
    (omitted_bound C k mark B D f A S limit)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at le
  exact le

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

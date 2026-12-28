module

public import Proofs.BeeKEM.Security.CommonPackMiss
public import Proofs.BeeKEM.Security.LivePossible

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

namespace Block

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable (D : Block m q B) (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q) (S : Sources P Unit)

theorem fan {d : Nat}
    (limit : ∀ᵐ x ∂draws S m q h, Public.Branching (A (Derived.tags x)) d) :
    D.error k G f A S ≤ d * D.scored k G f A S := by
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (measure_ne_top _ _))
    (G.measure_possible_of_fan f (fun x ↦ A (Derived.tags x)) k
      (fun _ t ↦ Game.Accept k true t ∧ ¬D.Qualifies k t) (draws S m q h) limit)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at le
  exact le

theorem scored_error : D.scored k G f A S ≤ D.error k G f A S := by
  rw [← D.scored_eq,← D.risk_eq]
  exact Route.missed_le ..

end Block

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

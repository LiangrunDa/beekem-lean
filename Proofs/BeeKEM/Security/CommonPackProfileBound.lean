module

public import Proofs.BeeKEM.Security.CommonPackProfile

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

namespace Profile

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable (V : Profile P m q h B)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q) (S : Sources P Unit)

section Fan

variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)

theorem fan {d : Nat}
    (limit : ∀ᵐ x ∂draws S m q h, Public.Branching (A (Derived.tags x)) d) :
    error V k G f A S ≤ d * scored V k G f A S := by
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (measure_ne_top _ _))
    (G.measure_possible_of_fan f (fun x ↦ A (Derived.tags x)) k
      (fun x t ↦ Game.Accept k true t ∧ ¬(V x).Qualifies k t) (draws S m q h) limit)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at le
  exact le

theorem scored_error : scored V k G f A S ≤ error V k G f A S := by
  let J := fun x ↦ (V x).design k
  have ok : ∀ x t, (V x).Qualifies k t ↔ (J x).ok t = true := fun x ↦ (V x).qualifies_iff k
  rw [← scored_eq V G f A S id J ok,← risk_eq V G f A S id J ok]
  exact Route.missed_le ..

end Fan

variable {X : Type} {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}

local notation "G" => generate m q h hh K e

theorem audit (R : Route.Branch P m q h X) (J : X → Design m q k L M)
    (fit : ∀ x t, (V x).Qualifies k t ↔ (J (R x)).ok t = true)
    {a d c : ℝ} (main : a = Route.gap R J S A hh K e f + d)
    (probe : diff (Route.Census.hit R J (Mass.any m) G f A S) = c) :
    Phase.Bounds a d c (error V k G f A S) (missed V k G f A S) := by
  have both := Phase.directional R J (Mass.any m) G f A S Mass.admits_any
  rw [missed_eq V G f A S R J fit] at both
  rw [main,← probe]
  refine ⟨?_,?_,?_⟩
  · rw [add_sub_cancel_right]
    exact (Route.gap_le R J f A S hh K e).trans_eq (risk_eq V G f A S R J fit)
  · rw [add_comm _ d, ← sub_sub, sub_self, zero_sub]
    exact both.1
  · rw [add_sub_cancel_right]
    exact both.2

end Profile

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

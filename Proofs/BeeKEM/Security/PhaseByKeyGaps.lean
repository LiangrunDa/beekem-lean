module

public import Proofs.BeeKEM.Security.CommonPackProfile
public import Proofs.BeeKEM.Security.PhaseGroupedProject

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

namespace Profile

open Phase (Captures clip cover switch attach player game_capture)

variable (V : Profile P m q h B) {lo hi : Nat} (k : Nat)
variable (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)

def gaps (p : Bool) (lo hi : Nat) : Set (Coins (Draw P m q h) (Bits n)) :=
  {ω | let t := (G.derived f).game.run (A (Derived.tags ω.1)) k (switch hi) ω
       (p = true ∨ Game.Accept k true t) ∧ ¬(V ω.1).serves k lo hi t}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

theorem gaps_eq (a : Bool) (p : Fin lo → Bits n) (ord : lo ≤ hi) :
    (if a then V.missed k G f (fun t ↦ player k hi p (A t)) S else
      V.scored k G f (fun t ↦ player k hi p (A t)) S) =
      (law (draws S m q h) (uniform n)).real (attach p ⁻¹' V.gaps k G f A a lo hi) := by
  cases a <;> apply congrArg (Measure.real _) <;> ext ω <;>
    have eq := game_capture G f (A (Derived.tags ω.1)) k p false ord ω
  · simpa only [Set.mem_preimage, gaps,Set.mem_ofPred_eq,Bool.false_eq_true,false_or] using!
      and_congr eq.score (not_congr ((V ω.1).captured k eq))
  · simpa only [Set.mem_preimage, gaps,Set.mem_ofPred_eq,true_or,true_and] using!
      not_congr ((V ω.1).captured k eq)

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem measurable_gaps (p : Bool) (lo hi : Nat) : MeasurableSet (V.gaps k G f A p lo hi) := by
  apply FreshTape.sections
  intro x
  exact ((G.derived f).measurable_run (A (Derived.tags x)) k (switch hi)
    (fun t ↦ (p = true ∨ Game.Accept k true t) ∧ ¬(V x).serves k lo hi t)).preimage
    (measurable_const.prodMk measurable_id)

end Profile

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

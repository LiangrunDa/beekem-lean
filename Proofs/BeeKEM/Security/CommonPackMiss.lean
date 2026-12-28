module

public import Proofs.BeeKEM.Security.CommonPackBlock
public import Proofs.BeeKEM.Security.PhaseBalance
public import Proofs.BeeKEM.Security.CommonRouteRisk

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

namespace Block

variable (D : Block m q B) (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

def ideal (ω : Coins (Draw P m q h) (Bits n)) :=
  Public.visible ((G.derived f).game.run (A (Derived.tags ω.1)) k (fun _ ↦ false) ω)

noncomputable def error : ℝ :=
  (draws S m q h).real {x | ∃ y, Game.Accept k true (ideal k G f A (x,y)) ∧
    ¬D.Qualifies k (ideal k G f A (x,y))}

noncomputable def missed : ℝ :=
  (law (draws S m q h) (uniform n)).real {ω | ¬D.Qualifies k (ideal k G f A ω)}

noncomputable def scored : ℝ :=
  (law (draws S m q h) (uniform n)).real {ω |
    Game.Accept k true (ideal k G f A ω) ∧ ¬D.Qualifies k (ideal k G f A ω)}

local notation "r₀" => (fun _ : Draw P m q h ↦ ())
local notation "j₀" => (fun _ : Unit ↦ D.design k)

theorem risk_eq : Route.risk r₀ j₀ G f A S = D.error k G f A S := by
  unfold Route.risk error
  congr 1
  ext x
  apply exists_congr
  intro y
  exact and_congr Iff.rfl (Bool.eq_false_iff.trans (D.qualifies_iff k _).symm.not)

theorem missed_eq :
    Route.Census.penalty r₀ j₀ (Mass.any m) G f A S = D.missed k G f A S := by
  rw [Route.Census.penalty_all]
  unfold Route.Census.miss missed
  congr 1
  ext ω
  let t := ideal k G f A ω
  change (true = true ∧ (D.design k).ok (Mass.positive t) = false) ↔ ¬D.Qualifies k t
  rw [and_iff_right rfl, Bool.eq_false_iff]
  exact (D.qualifies_iff k (Mass.positive t)).symm.not

theorem scored_eq :
    Route.missed r₀ j₀ G f A S false = D.scored k G f A S := by
  unfold Route.missed scored
  congr 1
  ext ω
  exact and_congr Iff.rfl (Bool.eq_false_iff.trans (D.qualifies_iff k _).symm.not)

theorem scored_le : D.scored k G f A S ≤ D.missed k G f A S :=
  measureReal_mono fun _ yes ↦ yes.2

end Block

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

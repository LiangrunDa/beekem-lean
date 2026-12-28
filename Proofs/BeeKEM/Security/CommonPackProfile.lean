module

public import Proofs.BeeKEM.Security.CommonPackFan
public import Proofs.BeeKEM.Security.CommonKeyedRoute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

abbrev Profile (P : Suite) (m q h B : Nat) := Draw P m q h → Block m q B

def Keyed.Policy.profile (F : Keyed.Policy.Family P m q h B) : Profile P m q h B :=
  fun x ↦
    let D := F (Derived.tags x)
    ⟨D.pos,D.online (table x),D.slice,D.causal,D.use⟩

namespace Profile

variable {X : Type} (V : Profile P m q h B)
    (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)

open Block (ideal)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def error : ℝ :=
  (draws S m q h).real {x | ∃ y, Game.Accept k true (ideal k G f A (x,y)) ∧
    ¬(V x).Qualifies k (ideal k G f A (x,y))}

noncomputable def missed : ℝ :=
  (law (draws S m q h) (uniform n)).real {ω | ¬(V ω.1).Qualifies k (ideal k G f A ω)}

noncomputable def scored : ℝ :=
  (law (draws S m q h) (uniform n)).real {ω |
    Game.Accept k true (ideal k G f A ω) ∧ ¬(V ω.1).Qualifies k (ideal k G f A ω)}

theorem scored_le : scored V k G f A S ≤ missed V k G f A S :=
  measureReal_mono fun _ yes ↦ yes.2

variable {k} (R : Route.Branch P m q h X) (J : X → Design m q k L M)
    (fit : ∀ x t, (V x).Qualifies k t ↔ (J (R x)).ok t = true)
include fit

theorem risk_eq : Route.risk R J G f A S = error V k G f A S := by
  unfold Route.risk error
  congr 1
  ext x
  apply exists_congr
  intro y
  exact and_congr Iff.rfl (Bool.eq_false_iff.trans (fit x _).symm.not)

theorem missed_eq :
    Route.Census.penalty R J (Mass.any m) G f A S = missed V k G f A S := by
  rw [Route.Census.penalty_all]
  unfold Route.Census.miss missed
  congr 1
  ext ω
  let t := ideal k G f A ω
  change (true = true ∧ (J (R ω.1)).ok (Mass.positive t) = false) ↔ ¬(V ω.1).Qualifies k t
  rw [and_iff_right rfl, Bool.eq_false_iff]
  exact (fit ω.1 (Mass.positive t)).symm.not

theorem scored_eq : Route.missed R J G f A S false = scored V k G f A S := by
  unfold Route.missed scored
  congr 1
  ext ω
  exact and_congr Iff.rfl (Bool.eq_false_iff.trans (fit ω.1 _).symm.not)

end Profile

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

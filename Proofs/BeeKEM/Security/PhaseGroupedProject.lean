module

public import Proofs.BeeKEM.Security.CommonPackMiss
public import Proofs.BeeKEM.Security.PhaseAutoProject

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

namespace Block

open Phase (Captures clip cover switch attach player game_capture)

variable (D : Block m q B) {lo hi : Nat} (k : Nat)

def serves (lo hi : Nat) (x : Transcript (User m)) : Prop :=
  ∃ i, cover lo hi D.use k x ((D.table.planWith D.slice).selected i (clip lo hi x))

theorem captured {x y : Transcript (User m)} (eq : Captures lo hi 0 k [] x y) :
    D.Qualifies k y ↔ D.serves k lo hi x := by
  apply exists_congr
  intro i
  rw [eq.valid]
  unfold RowPlan.selected Online.planWith
  simp only [eq.2.1,clip,Phase.window]

variable (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)

def projected (lo hi : Nat) : Set (Coins (Draw P m q h) (Bits n)) :=
  {ω | let t := (G.derived f).game.run (A (Derived.tags ω.1)) k (switch hi) ω
       Game.Accept k true t ∧ ¬D.serves k lo hi t}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

theorem scoring_eq (p : Fin lo → Bits n) (ord : lo ≤ hi) :
    D.scored k G f (fun t ↦ player k hi p (A t)) S =
      (law (draws S m q h) (uniform n)).real (attach p ⁻¹' D.projected k G f A lo hi) := by
  apply congrArg (Measure.real _)
  ext ω
  have eq := game_capture G f (A (Derived.tags ω.1)) k p false ord ω
  exact and_congr eq.score (not_congr (D.captured k eq))

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem measurable_projected (lo hi : Nat) : MeasurableSet (D.projected k G f A lo hi) := by
  apply FreshTape.sections
  intro x
  exact ((G.derived f).measurable_run (A (Derived.tags x)) k (switch hi)
    (fun t ↦ Game.Accept k true t ∧ ¬D.serves k lo hi t)).preimage
    (measurable_const.prodMk measurable_id)

end Block

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

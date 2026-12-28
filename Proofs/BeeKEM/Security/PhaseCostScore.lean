module

public import Proofs.BeeKEM.Security.PhaseCostExecution
public import Proofs.BeeKEM.Security.PhaseEvent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge

variable {U Ω S R V : Type} {P : Suite} {n q lo : Nat}

structure Capped (G : Game U Ω S R) (A : Game.Player U R) (q : Nat) : Prop where
  queries : Game.QueryBound A q
  same : ∀ k w ω, G.run A k w ω = G.run A (cap q k) w ω

namespace Capped

variable {G : Game U Ω S R} {A : Game.Player U R} (ok : Capped G A q)
    (k : Nat) (w : Nat → Bool) (ω : Ω) (b : Bool)

include ok

theorem safe : BeePred (G.run A k w ω).dag k (G.run A k w ω).log ↔
    BeePred (G.run A (cap q k) w ω).dag (cap q k) (G.run A (cap q k) w ω).log := by
  rw [← ok.same]
  exact pred_cap _ k (ok.queries.length G k w ω)

theorem accept : Game.Accept k b (G.run A k w ω) ↔
    Game.Accept (cap q k) b (G.run A (cap q k) w ω) := by
  rw [← ok.same]
  exact accept_cap k b (ok.queries.length G k w ω)

theorem wins : Game.Wins k b (G.run A k w ω) ↔
    Game.Wins (cap q k) b (G.run A (cap q k) w ω) := by
  rw [← ok.same]
  exact wins_cap k b (ok.queries.length G k w ω)

variable [MeasurableSpace Ω] (μ : Measure Ω)

theorem output : G.outputProb μ A k b w = G.outputProb μ A (cap q k) b w := by
  simp only [Game.outputProb,ok.accept k w]

theorem success : G.success μ A k b = G.success μ A (cap q k) b := by
  simp only [Game.success,ok.wins k]

theorem automatic : G.automatic μ A k b = G.automatic μ A (cap q k) b := by
  simp only [Game.automatic,ok.safe k]
  simp only [ok.same k]

theorem advantage : G.advantage μ A k = G.advantage μ A (cap q k) := by
  rw [Game.advantage,Game.advantage,ok.success k true,ok.success k false]

theorem ki : G.ki μ A k = G.ki μ A (cap q k) := by
  simp only [Game.ki,ok.output k]

end Capped

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)

theorem capped {A : Player U P n} (bound : Game.QueryBound A q) :
    Capped (D.derived f).game A q :=
  ⟨bound,fun k w ω ↦ run_cap D f k ω w bound⟩

theorem original_capped {A : Player U P n} (bound : Game.QueryBound A q) :
    Capped D.controller.source.game A q :=
  ⟨bound,fun k w ω ↦ run_original_cap D k ω w bound⟩

theorem tagged_capped (tag : Ω → V) {A : Game.Player U (Tag.Reply V (Answer U P n))}
    (bound : Game.QueryBound A q) : Capped ((D.derived f).tagged tag).game A q := by
  refine ⟨bound,?_⟩
  intro k w ω
  rw [Source.tagged_run,Source.tagged_run]
  exact run_cap D f k ω w (Tag.specialize_queries bound _)

theorem derivedEvent_cap {B : Ω → Player U P n}
    (bound : ∀ x, Game.QueryBound (B x) q) (k : Nat) (b : Bool) :
    D.derivedEvent f B k b = D.derivedEvent f B (cap q k) b := by
  ext ω
  exact (capped D f (bound ω.1)).accept k _ ω true

theorem mixed_cap {B : Ω → Player U P n}
    (bound : ∀ x, Game.QueryBound (B x) q) (k i : Nat) :
    mixed D f B k i = mixed D f B (cap q k) i := by
  ext ω
  exact (capped D f (bound ω.1)).accept k _ ω true

variable [MeasurableSpace Ω] (μ : Measure Ω)

theorem gap_cap {B : Ω → Player U P n}
    (bound : ∀ x, Game.QueryBound (B x) q) (k : Nat) :
    gap D f B k μ = gap D f B (cap q k) μ := by
  simp only [gap,derivedEvent_cap D f bound k]

theorem segment_gap {B : Ω → Player U P n} (bound : ∀ x, Game.QueryBound (B x) q)
    (k hi : Nat) (p : Fin lo → Bits n) :
    gap D f (fun x ↦ player k hi p (B x)) k μ =
      gap D f (fun x ↦ player (cap q k) (min hi q) (trim q p) (B x)) (cap q k) μ := by
  rw [gap_cap D f μ (fun x ↦ limit k hi p (bound x))]
  congr 1
  funext x
  exact player_finite _ _ _ (bound _)

end Proofs.BeeKEM.Security.Live.Phase

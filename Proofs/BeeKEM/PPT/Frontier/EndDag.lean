module

public import Proofs.BeeKEM.PPT.Frontier.FocusSecurity

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning Agreement ClientView

private theorem observed_bound {M Q : Nat} (v : Observe.State (User M))
    (rs : List (Request (User M)))
    (ok : Kept unitWire 0 v.log.length (unitBound M) v.s)
    (le : (Observe.run v rs).value.log.length ≤ Q+1) :
    DagBound Q (Observe.run v rs).value.dag := by
  induction rs generalizing v with
  | nil => exact ok.dag le
  | cons req rs ih =>
    refine ih (Observe.step v req).value ?_ le
    rw [Observe.step_log, List.length_append, List.length_singleton]
    exact ok.syntax_step req

theorem joint_bound {P : Suite} {M Q H n : Nat} (G : Data (User M) (Draw P M Q H) P n)
    (f : Transform (Draw P M Q H) n) (A : Derived.Tagged P n M Q) (k : Nat)
    (ω : Coins (Draw P M Q H) (Bits n)) (b : Bool)
    (lim : ∀ ids, Game.QueryBound (A ids) (Q+1)) :
    DagBound Q (Joint.run k G f A ω b).dag := by
  have seen := Observe.observes G f k ω (fun _ ↦ b) (A (Derived.tags ω.1))
  change DagBound Q ((G.derived f).game.run (A (Derived.tags ω.1)) k (fun _ ↦ b) ω).dag
  rw [← seen.2]
  apply observed_bound _ _ .empty
  rw [seen.1]
  exact (lim _).length (G.derived f).game k (fun _ ↦ b) ω

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

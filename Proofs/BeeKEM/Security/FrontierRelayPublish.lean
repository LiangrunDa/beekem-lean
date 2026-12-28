module

public import Proofs.BeeKEM.Security.FrontierRelay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier.Relay

open Finset

variable {U : Type} [DecidableEq U] {P : Suite}

private theorem preserve {v z : BeeKEM.Sample U P} {s R : View} {b : U}
    (old : Recorded v s b R) (later : Extends v z) (sub : s ⊆ v.seen) :
    Recorded z s b R := by
  rintro x ne j ⟨hj,⟨τ,sent⟩,maximal⟩
  refine old x ne j ⟨hj,⟨τ,(later.op _ (sub hj)).symm.trans sent⟩,?_⟩
  intro l hl t rot
  exact maximal _ hl t ((later.op _ (sub hl)).trans rot)

theorem publish {g : Group U P} {R : View} (old : Ready g R) (a : Action U P)
    (legal : a.Enabled (g.tree a.author)) : Ready (g.publish a legal) R := by
  have later := g.publish_extends a legal
  have inbox (b : U) : Recorded (g.publish a legal).whole (g.advance a b) b R := by
    intro x ne j last
    have prev : j ∈ g.inbox b := by
      have hj := last.1
      rw [Group.advance] at hj
      split at hj
      · rename_i eq
        rcases mem_insert.mp hj with rfl | mem
        · obtain ⟨τ,sent⟩ := last.2.1
          change g.actions a g.rank = .update x τ at sent
          rw [Group.actions_new] at sent
          have who : a.author = x := congrArg Action.author sent
          exact (ne (eq.trans who).symm).elim
        exact mem
      exact hj
    exact preserve (old.1 b) later (g.sub b) x ne j (last.restrict (g.inbox_sub a b) prev)
  refine ⟨inbox,?_⟩
  intro e he
  change e ∈ insert g.rank g.whole.seen at he
  rcases mem_insert.mp he with rfl | he
  · change Recorded (g.publish a legal).whole ((g.network a).dag.atEvent g.rank)
      (g.actions a g.rank).author R
    rw [DAG.atEvent,Group.past_new,Group.actions_new]
    simpa only [Group.advance,ite_true] using inbox a.author
  rw [DAG.atEvent,later.past e he,later.op e he]
  exact preserve (old.2 e he) later (g.whole.net.dag.event_subset g.whole.closed he)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier.Relay

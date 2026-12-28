module

public import Proofs.BeeKEM.Security.LiveAdaptiveTailWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {Ω : Type} {n h : Nat} [DecidableEq U] {a b : U} {xs : List U}

theorem stable {I : Public.Inputs U P} {g d z : Public.Group U P} {p : Nat} {y : Sample U P}
    (ok : Timeline I a b xs p g d) (endgame : Recovery.Trail d z)
    (net : y.net = z.net) (seen : y.seen = z.seen) : SameTree a b xs p y := by
  have trail := ok.trail.trans endgame
  refine ⟨?_, ⟨g.seen, ?_, fun u i hit ↦ ?_⟩⟩
  · rw [net, trail.old.past _ ok.prepared.active,
      (trail.old.restrict (g.closed _ ok.prepared.active)).materialize]
    exact ok.prepared.depth
  · have depth := ok.prepared.toLeader.height
    rw [ok.prepared.toLeader.leader_view] at depth
    rw [net, trail.old.materialize]
    exact depth
  · rw [net, seen]
    have op := ok.joined.sent _ _ hit
    exact ⟨endgame.seen op.1, (endgame.old.past _ op.1).trans op.2.2⟩

variable (D : Data U Ω P n) (f : Transform Ω n) (k p : Nat) (watch : Watch)
    (good : (a :: b :: xs).Nodup) (w : Nat → Bool) (x : Ω) (t : Nat → Bits n)
    (s : Rules U P n h)

include good

theorem same_derived :
    SameTree a b xs p (D.derivedFinal f (player a b xs p watch s) k w (x,t)) := by
  let I := D.publicInputs x
  let us := a :: b :: xs
  let e := target p xs.length
  let used := spent (counter a e) us
  obtain ⟨fixed, prior, route, _, state⟩ := selected a b xs p watch s D f x k t w
  let plan := s.late prior
  obtain ⟨g, ready, start⟩ := prepare I k p watch good
  obtain ⟨d, first, sync⟩ := before I k start
  have timeline : Timeline I a b xs p g d := ⟨start, sync, Recovery.Trail.of_feed I k g ∅ first.state⟩
  have headRun : Run I k (none, ∅) fixed (some d, used) (record I k (none, ∅) fixed) :=
    ⟨(route_record I k route (none, ∅)).1.symm.trans (ready.append first).state, rfl⟩
  let z := rolled I plan.times d us
  have later := rolled.run I k used plan.times sync.active (List.Subset.refl us)
  have trace := headRun.append (later.append (expose_run I k used z (us.filter plan.expose)))
  have eq := Recovery.final k D f (x,t) w _ s.guess trace
  rw [Data.derivedFinal, state]
  exact stable timeline (rolled.trail _ _ _ _) eq.1 eq.2

theorem same_original :
    SameTree a b xs p (D.controller.final (player a b xs p watch s) k w (x,t)) := by
  have ok := same_derived D Data.unchanged k p watch good w x t s
  simp only [Data.derivedFinal, D.original] at ok
  exact ok

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual

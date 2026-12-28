module

public import Proofs.BeeKEM.Security.LiveAdaptiveWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {Ω : Type} {n h : Nat} [DecidableEq U] {a b : U} {xs : List U}
    (D : Data U Ω P n) (f : Transform Ω n) (k p : Nat) (watch : Watch)
    (good : (a :: b :: xs).Nodup) (w : Nat → Bool) (ω : SingleChallenge.Coins Ω (Bits n))
    (s : Decisions U P n h)

include good

theorem same_derived :
    let y := D.derivedFinal f (player a b xs p watch s) k w ω
    SameTree a b xs p y := by
  intro y
  obtain ⟨fixed, prior, route, _, state⟩ := selected a b xs p watch s (D.derived f).game k w ω
  let r := s.rotations prior
  obtain ⟨g, d, timeline, _, trace⟩ := run (D.publicInputs ω.1) k p r.val watch good
  rw [← split a b xs p watch r] at trace
  obtain ⟨_, closed, _⟩ := routed (D.publicInputs ω.1) k route
    (remaining (a :: b :: xs) r) trace
  let z := rolled (D.publicInputs ω.1) r.val d (a :: b :: xs)
  have eq : y.net = z.net ∧ y.seen = z.seen := by
    unfold y Data.derivedFinal
    rw [state]
    exact Recovery.final k D f ω w _ s.guess closed
  refine ⟨?_, ⟨g.seen, ?_, fun u i hit ↦ ?_⟩⟩
  · rw [eq.1]; exact timeline.repair_depth _
  · have depth := timeline.prepared.toLeader.height
    rw [timeline.prepared.toLeader.leader_view] at depth
    rw [eq.1, show z.net.materialize g.seen = g.net.materialize g.seen from
      (timeline.history r.val).old.materialize]
    exact depth
  · rw [eq.1, eq.2]
    exact ⟨(rolled.trail _ _ _ _).seen (timeline.joined.sent _ _ hit).1, timeline.prior r.val hit⟩

theorem same_original :
    let y := D.controller.final (player a b xs p watch s) k w ω
    SameTree a b xs p y := by
  have ok := same_derived D Data.unchanged k p watch good w ω s
  simp only [Data.derivedFinal, D.original] at ok
  exact ok

omit good

namespace Path

variable {p i j : Nat} {u x : U} {s : Decisions U P n h} {watch : Watch} {tr : Transcript U}
    (path : Path a b xs p watch s tr)

include path

theorem parallel (left : (u,i) ∈ (a :: b :: xs).zipIdx (target p xs.length))
    (right : (x,j) ∈ (a :: b :: xs).zipIdx (target p xs.length)) (ne : i ≠ j) :
    Concurrent tr.dag i j := by
  obtain ⟨_, _, ok, _⟩ := path.reached
  exact ok.parallel left right ne

theorem healed (pos : 0 < j) (le : j ≤ p+1)
    (hit : (u,i) ∈ (a :: b :: xs).zipIdx (target p xs.length)) :
    PCS tr.dag tr.log i a j := by
  obtain ⟨_, _, ok, edits⟩ := path.reached
  obtain ⟨e, update, early, late⟩ := ok.healed pos le hit
  exact ⟨e, edits.update.mpr update, early, late⟩

end Path

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

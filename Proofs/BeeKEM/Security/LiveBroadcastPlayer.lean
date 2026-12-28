module

public import Proofs.BeeKEM.Security.LiveBroadcastAllowed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast

open Live.Wave IdealSecret SingleChallenge

variable {U : Type} {P : Suite}

variable {Ω : Type} {n : Nat} [DecidableEq U] {a b : U} {xs : List U}

def player (a b : U) (xs : List U) (p r : Nat) (watch : Watch) (judge : Round.Judge U P n) :=
  Growing.play (requests a b xs p r watch) judge

variable (D : Data U Ω P n) (f : Transform Ω n) (k p r : Nat) (watch : Watch)
    (good : (a :: b :: xs).Nodup) (w : Nat → Bool) (ω : Coins Ω (Bits n))

include good

theorem derived (guess : Round.Judge U P n) :
    let tr := (D.derived f).game.run (player a b xs p r watch guess) k w ω
    Reached P a b xs p r watch tr.dag tr.log := by
  obtain ⟨_, _, h, _, trace⟩ := run (D.publicInputs ω.1) k p r watch good
  have eq := trace.derived ω.2 w D f ω.1 guess
  intro tr
  change Reached _ _ _ _ _ _ _ (Public.visible tr).dag (Public.visible tr).log
  rw [show Public.visible tr = _ from eq]
  exact h.reached

theorem original (guess : Round.Judge U P n) :
    let tr := D.controller.source.game.run (player a b xs p r watch guess) k w ω
    Reached P a b xs p r watch tr.dag tr.log := by
  rw [← D.original]
  exact derived D Data.unchanged k p r watch good w ω guess

theorem scored (pos : 0 < k) (le : k ≤ r) :
    let tr := (D.derived f).game.run (player a b xs p r watch (fun _ ↦ true)) k w ω
    let us := a :: b :: xs
    let e := target p xs.length
    ∀ j < us.length, Screen.Accept k (e+j-1) tr := by
  obtain ⟨_, _, _, _, trace⟩ := run (D.publicInputs ω.1) k p r watch good
  intro tr us e j lt
  have eq : tr.guess = true :=
    congrArg Transcript.guess (trace.derived ω.2 w D f ω.1 (fun _ ↦ true))
  have ok := derived D f k p r watch good w ω (fun _ ↦ true)
  have yes : Game.Accept k true tr := ⟨(ok.predicate k).mpr ⟨pos, le⟩, eq⟩
  have sub : e+j-1+1 = e+j := by unfold e target; omega
  obtain ⟨hc, hu⟩ := ok.event (item e lt)
  refine ⟨yes, ⟨us[j], counter a e us[j], ?_⟩, us[j], ?_⟩
  · rw [sub]; exact hc
  · rw [sub]; exact hu

theorem scored_original (pos : 0 < k) (le : k ≤ r) :
    let tr := D.controller.source.game.run (player a b xs p r watch (fun _ ↦ true)) k w ω
    let us := a :: b :: xs
    let e := target p xs.length
    ∀ j < us.length, Screen.Accept k (e+j-1) tr := by
  rw [← D.original]
  exact scored D Data.unchanged k p r watch good w ω pos le

omit good

structure SameTree (a b : U) (xs : List U) (p : Nat) (y : Sample U P) : Prop where
  before : (y.net.materialize (y.net.dag.past (p+3))).depth = 2
  shared : ∃ v, (y.net.materialize v).depth = Nat.clog 2 (xs.length+3) ∧
    ∀ u i, (u,i) ∈ (a :: b :: xs).zipIdx (target p xs.length) →
      i ∈ y.seen ∧ y.net.dag.past i = v

include good

theorem same_derived (guess : Round.Judge U P n) :
    let y := D.derivedFinal f (player a b xs p r watch guess) k w ω
    SameTree a b xs p y := by
  obtain ⟨g, d, h, _, trace⟩ := run (D.publicInputs ω.1) k p r watch good
  intro y
  let z := rolled (D.publicInputs ω.1) r d (a :: b :: xs)
  have eq : y.net = z.net ∧ y.seen = z.seen := Recovery.final k D f ω w _ guess trace
  refine ⟨?_, ⟨g.seen, ?_, fun u i hit ↦ ?_⟩⟩
  · rw [eq.1]; exact h.repair_depth _
  · have height := h.prepared.toLeader.height
    rw [h.prepared.toLeader.leader_view] at height
    rw [eq.1, show z.net.materialize g.seen = g.net.materialize g.seen from
      (h.history r).old.materialize]
    exact height
  · rw [eq.1, eq.2]
    exact ⟨(rolled.trail _ _ _ _).seen (h.joined.sent _ _ hit).1, h.prior r hit⟩

theorem same_original (guess : Round.Judge U P n) :
    let y := D.controller.final (player a b xs p r watch guess) k w ω
    SameTree a b xs p y := by
  have ok := same_derived D Data.unchanged k p r watch good w ω guess
  simp only [Data.derivedFinal, D.original] at ok
  exact ok

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast

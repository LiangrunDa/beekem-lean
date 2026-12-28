module

public import Proofs.BeeKEM.Security.LiveGrowingLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing

open IdealSecret Wave

variable {U Ω : Type} {P : Suite} {n k r : Nat} {a b : U} {xs : List U}

theorem challenge_count (good : (a :: b :: xs).Nodup) (r : Nat) (sa sb : View) :
    challengeCount (log a b xs r sa sb) = 2 := by
  have start : (setupLog a b xs).countP Query.isChallenge = 0 := by
    apply List.countP_eq_zero.mpr
    intro q mem
    have ok := early good q mem
    cases q <;> first | contradiction | exact Bool.false_ne_true
  have turn (u : U) (e : Nat) : (turns u e r).countP Query.isChallenge = 0 := by
    apply List.countP_eq_zero.mpr
    intro q mem
    obtain ⟨_, _, rfl⟩ := turns_only _ _ _ mem
    exact Bool.false_ne_true
  have sent (u : U) (c : Nat) (ys : List U) :
      (deliveries u c ys).countP Query.isChallenge = 0 := by
    apply List.countP_eq_zero.mpr
    intro q mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact Bool.false_ne_true
  simp only [challengeCount, log, firstLog, exchangeLog, List.countP_append, start, turn, sent]
  rfl

variable [DecidableEq U]

structure Reached (P : Suite) (a b : U) (xs : List U) (k r : Nat)
    (dag : DAG) (qs : List (Query U)) : Prop where
  received : Archive.AllReceived qs
  enroll : Archive.EnrollOrder qs
  count : challengeCount qs = 2
  updated : Query.update a 1 ∈ qs ∧ Query.update a 3 ∈ qs
  first : Query.challenge a (xs.length+5) (xs.length+4) ∈ qs
  second : Query.challenge b 1 (xs.length+5) ∈ qs
  concurrent : Concurrent dag (xs.length+4) (xs.length+5)
  heights : ∃ N : Network U P, N.dag = dag ∧
    (N.materialize (dag.past 1)).depth = 1 ∧
    (N.materialize (dag.past 3)).depth = 2 ∧
    (N.materialize (dag.past (xs.length+4))).depth = Nat.clog 2 (xs.length+3) ∧
    (N.materialize (dag.past (xs.length+5))).depth = Nat.clog 2 (xs.length+3)
  leaks : ∃ sa sb, Query.compromise a sa ∈ qs ∧ Query.compromise b sb ∈ qs ∧
    ∀ _ : 0 < r, (∀ o, o ∈ ctou dag qs sa ↔ o = xs.length + 6 + (r-1)) ∧
      (∀ o, o ∈ ctou dag qs sb ↔ o = xs.length + 6 + r + (r-1))
  predicate : 0 < k → k ≤ r → BeePred dag k qs

omit [DecidableEq U] in
theorem early_updates (a b : U) (xs : List U) :
    Query.update a 1 ∈ setupLog a b xs ∧ Query.update a 3 ∈ setupLog a b xs := by
  induction xs with
  | nil => simp [setupLog, beginLog, sentLog]
  | cons _ _ ih => exact ⟨List.mem_append_left _ ih.1, List.mem_append_left _ ih.2⟩

theorem Reached.cut {dag : DAG} {qs : List (Query U)} (h : Reached P a b xs k r dag qs)
    {x : U} {c i : Nat} (hit : Query.challenge x c i ∈ qs) (pos : 0 < i) :
    Archive.CutLog qs i := .of_order h.received h.enroll hit pos

theorem reached (I : Public.Inputs U P) (k r : Nat) {g : Public.Group U P}
    {v : View} (h : Joined a b xs v (xs.length+4) g) :
    let d := finish I a b g r
    Reached P a b xs k r d.net.dag (log a b xs r (d.inbox a) (d.inbox b)) := by
  let d := finish I a b g r
  let qs := log a b xs r (d.inbox a) (d.inbox b)
  have early : ∀ q ∈ setupLog a b xs, q ∈ qs := fun _ mem ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ mem))))
  have firstTwo := finish.twoHeights I r h
  obtain ⟨one, three⟩ := early_updates a b xs
  obtain ⟨left, right⟩ := compromised a b xs r (d.inbox a) (d.inbox b)
  refine ⟨received I r h, enroll h.distinct, challenge_count h.distinct r _ _,
    ⟨early _ one, early _ three⟩, challengeA _ _ _ _ _ _, challengeB _ _ _ _ _ _,
    finish.concurrent I r h,
    ⟨d.net, rfl, firstTwo.first, firstTwo.second, finish.laterHeights I r h⟩,
    ⟨_, _, left, right, ?_⟩, fun pos le ↦ safe I r h pos le⟩
  exact fun pos ↦ ⟨(finish.aWindow I r h).latest (fun _ ↦ aTurns _ _ _) pos,
    (finish.bWindow I r h).latest (fun _ ↦ bTurns _ _ _) pos⟩

def player (a b : U) (xs : List U) (r : Nat) (guess : Round.Judge U P n) :=
  play (requests a b xs r) guess

variable (D : Data U Ω P n) (k r : Nat) (guess : Round.Judge U P n)
    (good : (a :: b :: xs).Nodup) (w : Nat → Bool) (ω : SingleChallenge.Coins Ω (Bits n))

include good

theorem derived (f : Transform Ω n) :
    let tr := (D.derived f).game.run (player a b xs r guess) k w ω
    Reached P a b xs k r tr.dag tr.log := by
  obtain ⟨v, g, sync, step⟩ := run (D.publicInputs ω.1) k r good
  have eq := step.derived ω.2 w D f ω.1 guess
  intro tr
  have dag : tr.dag = (finish (D.publicInputs ω.1) a b g r).net.dag :=
    congrArg Transcript.dag eq
  let d := finish (D.publicInputs ω.1) a b g r
  have calls : tr.log = log a b xs r (d.inbox a) (d.inbox b) := congrArg Transcript.log eq
  rw [dag, calls]
  exact reached _ _ _ sync

theorem original :
    let tr := D.controller.source.game.run (player a b xs r guess) k w ω
    Reached P a b xs k r tr.dag tr.log := by
  obtain ⟨v, g, sync, step⟩ := run (D.publicInputs ω.1) k r good
  have eq := step.original ω.2 w D ω.1 guess
  intro tr
  have dag : tr.dag = (finish (D.publicInputs ω.1) a b g r).net.dag :=
    congrArg Transcript.dag eq
  let d := finish (D.publicInputs ω.1) a b g r
  have calls : tr.log = log a b xs r (d.inbox a) (d.inbox b) := congrArg Transcript.log eq
  rw [dag, calls]
  exact reached _ _ _ sync

end Proofs.BeeKEM.Security.Live.Growing

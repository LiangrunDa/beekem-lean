module

public import Proofs.BeeKEM.Security.LiveGrowingRecoverHistory
public import Proofs.BeeKEM.Security.GeneralSelectReady

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery

open Live.Wave IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {a b u : U} {xs : List U} {sa sb s : View}
    {n k r m c i ctr : Nat}

theorem logs {z : Query U} : z ∈ log a b xs r sa sb ↔
    z = .compromise a {1} ∨ z ∈ Growing.log a b xs r sa sb := mem

theorem challenge (good : (a :: b :: xs).Nodup)
    (hc : Query.challenge u ctr c ∈ log a b xs r sa sb) :
    c = xs.length+4 ∨ c = xs.length+5 :=
  entries good ((logs.mp hc).resolve_left (by simp))

theorem initial_update (hc : Query.update u i ∈ setupLog a b xs) :
    u = a ∧ (i = 1 ∨ i = 3) := by
  induction xs with
  | nil =>
    simpa [setupLog, beginLog, sentLog, addedLog, deliveries, and_or_left] using hc
  | cons x xs ih =>
    rw [setupLog, List.mem_append] at hc
    apply ih
    apply hc.resolve_right
    intro late
    rcases List.mem_cons.mp late with bad | sent
    · contradiction
    obtain ⟨_, _, bad⟩ := List.mem_map.mp sent
    contradiction

theorem update_range (hc : Query.update u i ∈ log a b xs r sa sb)
    (low : 3 ≤ i) (high : i ≤ xs.length+5) :
    (u = a ∧ i = 3) ∨ i = xs.length+4 ∨ i = xs.length+5 := by
  have old := (logs.mp hc).resolve_left (by simp)
  simp only [Growing.log, firstLog, List.mem_append] at old
  rcases old with ((((prev | pair) | sent) | left) | right) | leak
  · obtain ⟨author, ids⟩ := initial_update prev
    exact .inl ⟨author, by omega⟩
  · simp only [pairLog, receipt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Query.update.injEq, reduceCtorEq] at pair
    exact pair.elim (fun x ↦ .inr (.inl x.2)) (fun x ↦ .inr (.inr x.2))
  · rcases List.mem_append.mp sent with h | h <;>
      obtain ⟨_, _, bad⟩ := List.mem_map.mp h <;> contradiction
  · obtain ⟨_, le, eq⟩ := turns_only _ _ _ left
    have := (Query.update.inj eq).2
    omega
  · obtain ⟨_, le, eq⟩ := turns_only _ _ _ right
    have := (Query.update.inj eq).2
    omega
  · simp at leak

theorem healing_record (a b : U) (xs : List U) (r : Nat) (sa sb : View) :
    Query.update a 1 ∈ log a b xs r sa sb ∧ Query.update a 3 ∈ log a b xs r sa sb := by
  have early : ∀ z ∈ setupLog a b xs, z ∈ log a b xs r sa sb :=
    fun _ h ↦ logs.mpr (.inr (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))))))
  exact ⟨early _ (early_updates _ _ _).1, early _ (early_updates _ _ _).2⟩

variable [DecidableEq U] {D : Data U Ω P n} {x : Ω} {g d : Public.Group U P}

namespace Timeline

local notation "done" => Growing.finish (D.publicInputs x) a b d r
local notation "hist" => log a b xs r (Public.Group.inbox done a) (Public.Group.inbox done b)

variable (h : Timeline D x r a b xs g d)
include h

theorem recovered_at {c : Nat} (which : c = xs.length+4 ∨ c = xs.length+5) :
    PCS (done).net.dag hist c a 1 := by
  refine ⟨3, (healing_record ..).2, h.before, Finset.mem_insert_of_mem ?_⟩
  rw [h.prior which]
  exact h.prepared.three

theorem safe (pos : 0 < k) (le : k ≤ r) : BeePred (done).net.dag k hist := by
  intro u ctr c target y seen leak o ho
  have which := challenge h.prepared.distinct target
  rcases logs.mp leak with eq | old
  · obtain ⟨rfl, rfl⟩ := Query.compromise.inj eq
    obtain rfl : o = 1 := Finset.mem_singleton.mp (ctou_seen ho).1
    exact .inr (.inl (h.recovered_at which))
  have mem : c ∈ d.seen := which.elim
    (fun eq ↦ eq.symm ▸ h.synced.firstMem) (fun eq ↦ eq.symm ▸ h.synced.secondMem)
  left
  rcases entries h.prepared.distinct old with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (finish.aWindow _ r h.synced).forward
      (fun _ lt ↦ logs.mpr (.inr (aTurns _ _ _ lt))) pos le mem ho
  · exact (finish.bWindow _ r h.synced).forward
      (fun _ lt ↦ logs.mpr (.inr (bTurns _ _ _ lt))) pos le mem ho

end Timeline

structure Reached (a b : U) (xs : List U) (k r : Nat) (dag : DAG) (qs : List (Query U)) : Prop where
  shapes : ∃ sa sb, qs = log a b xs r sa sb
  early : Query.compromise a {1} ∈ qs ∧ 1 ∈ ctou dag qs {1}
  latest : ∃ sa sb, Query.compromise a sa ∈ qs ∧ Query.compromise b sb ∈ qs ∧
    xs.length+4 ∈ sa ∧ xs.length+5 ∈ sa ∧ xs.length+4 ∈ sb ∧ xs.length+5 ∈ sb
  updates : Query.update a 1 ∈ qs ∧ Query.update a 3 ∈ qs
  first : Query.challenge a (xs.length+5) (xs.length+4) ∈ qs ∧
    Query.update a (xs.length+4) ∈ qs
  second : Query.challenge b 1 (xs.length+5) ∈ qs ∧ Query.update b (xs.length+5) ∈ qs
  parallel : Concurrent dag (xs.length+4) (xs.length+5)
  restored : PCS dag qs (xs.length+4) a 1 ∧ PCS dag qs (xs.length+5) a 1
  predicate : 0 < k → k ≤ r → BeePred dag k qs

theorem Timeline.reached (h : Timeline D x r a b xs g d) (k : Nat) :
    let z := Growing.finish (D.publicInputs x) a b d r
    Reached a b xs k r z.net.dag (log a b xs r (z.inbox a) (z.inbox b)) := by
  intro z
  let qs := log a b xs r (z.inbox a) (z.inbox b)
  have one : 1 ∈ ctou z.net.dag qs {1} := by
    apply head_update_mem _ ⟨a, (healing_record ..).1⟩
    refine ⟨Finset.mem_singleton_self _, fun j hj ↦ ?_⟩
    obtain rfl := Finset.mem_singleton.mp hj
    exact z.net.dag.not_past _
  have seen (u : U) (leak : Query.compromise u (z.inbox u) ∈
      Growing.log a b xs r (z.inbox a) (z.inbox b)) :
      xs.length+4 ∈ z.inbox u ∧ xs.length+5 ∈ z.inbox u :=
    ⟨received _ _ h.synced _ _ _ (challengeA ..) (Nat.succ_pos _) _ _ leak,
      received _ _ h.synced _ _ _ (challengeB ..) (Nat.succ_pos _) _ _ leak⟩
  obtain ⟨l, r'⟩ := compromised a b xs r (z.inbox a) (z.inbox b)
  refine ⟨⟨_, _, rfl⟩, ⟨logs.mpr (.inl rfl), one⟩,
    ⟨_, _, logs.mpr (.inr l), logs.mpr (.inr r'), (seen a l).1, (seen a l).2, seen b r'⟩,
    healing_record .., ⟨logs.mpr (.inr (challengeA ..)), ?_⟩,
    ⟨logs.mpr (.inr (challengeB ..)), ?_⟩, finish.concurrent _ r h.synced,
    ⟨h.recovered_at (.inl rfl), h.recovered_at (.inr rfl)⟩, h.safe⟩ <;>
    simp [logs, Growing.log, firstLog, pairLog, receipt]

variable (D : Data U Ω P n) (f : Transform Ω n) (k r : Nat)
    (good : (a :: b :: xs).Nodup) (w : Nat → Bool) (ω : Coins Ω (Bits n))

include good

theorem derived (guess : Round.Judge U P n) :
    let tr := (D.derived f).game.run (player a b xs r guess) k w ω
    Reached a b xs k r tr.dag tr.log := by
  obtain ⟨_, _, history, run⟩ := timeline D ω.1 k r good
  have eq := run.derived ω.2 w D f ω.1 guess
  intro tr
  change Reached _ _ _ _ _ (Public.visible tr).dag (Public.visible tr).log
  rw [show Public.visible tr = _ from eq]
  exact history.reached k

theorem original (guess : Round.Judge U P n) :
    let tr := D.controller.source.game.run (player a b xs r guess) k w ω
    Reached a b xs k r tr.dag tr.log := by
  rw [← D.original]
  exact derived D Data.unchanged k r good w ω guess

theorem scored (pos : 0 < k) (le : k ≤ r) :
    let tr := (D.derived f).game.run (player a b xs r (fun _ ↦ true)) k w ω
    Screen.Accept k (xs.length+3) tr ∧ Screen.Accept k (xs.length+4) tr := by
  obtain ⟨_, _, history, run⟩ := timeline D ω.1 k r good
  intro tr
  have eq : tr.guess = true := congrArg Transcript.guess
    (run.derived ω.2 w D f ω.1 (fun _ ↦ true))
  have ok := derived D f k r good w ω (fun _ ↦ true)
  have yes : Game.Accept k true tr := ⟨ok.predicate pos le, eq⟩
  exact ⟨⟨yes, ⟨a, _, ok.first.1⟩, a, ok.first.2⟩, ⟨yes, ⟨b, _, ok.second.1⟩, b, ok.second.2⟩⟩

end Proofs.BeeKEM.Security.Live.Growing.Recovery

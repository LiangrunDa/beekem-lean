module

public import Proofs.BeeKEM.Security.LiveWaveRoundRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave

open IdealSecret

variable {U : Type} {P : Suite} {m n : Nat} [DecidableEq U]
  (I : Public.Inputs U P) (k : Nat)

def span (s : Public.State U P) := s.1.elim ∅ Public.Group.seen

theorem deliver_span (s : Public.State U P) (a : U) (c : Nat) (x : U) :
    span (I.plain k s (.deliver a c x)).state = span s := by
  rcases s with ⟨_ | g, used⟩
  · rfl
  · change (g.deliver a c x).state.elim ∅ Public.Group.seen = _
    unfold Public.Group.deliver
    split
    · rfl
    · split_ifs <;> rfl

theorem send_span (s : Public.State U P) (a : U) (c : Nat) (ys : List U) :
    span (feed I k s (sendTo a c ys)) = span s := by
  induction ys generalizing s with
  | nil => rfl
  | cons x ys ih => exact (ih _).trans (deliver_span I k s a c x)

theorem setup_span {a : U} {xs : List U} (good : (a :: xs).Nodup) :
    let v := span (feed I k (none, ∅) (setup a xs))
    v = Finset.Ico 1 (xs.length + 1) ∧ nextId v = xs.length + 1 := by
  induction xs with
  | nil =>
    change (∅ : View) = Finset.Ico 1 1 ∧ nextId ∅ = 1
    simp
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp good
    obtain ⟨new, distinct⟩ := List.nodup_cons.mp rest
    have prev : (a :: xs).Nodup :=
      List.nodup_cons.mpr ⟨fun ha ↦ fresh (List.mem_cons_of_mem _ ha), distinct⟩
    have out : x ∉ a :: xs := by
      intro hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact fresh List.mem_cons_self
      · exact new hx
    obtain ⟨g, old, joined⟩ := build I k prev
    specialize ih prev
    rw [old] at ih
    change g.seen = Finset.Ico 1 (xs.length + 1) ∧ nextId g.seen = xs.length + 1 at ih
    rw [setup, invitations, ← List.cons_append, feed_append, ← setup, old]
    change let v := span (feed I k (I.plain k (some g, ∅) (.add a x)).state _)
           v = _ ∧ nextId v = _
    rw [send_span]
    have step : span (I.plain k (some g, ∅) (.add a x)).state = insert (nextId g.seen) g.seen := by
      simp only [Public.Inputs.plain, Public.Inputs.process, joined.allowed out, ↓reduceIte]
      rfl
    rw [step, List.length_cons]
    dsimp only
    rw [nextId_insert, ih.2, ih.1, Nat.Ico_succ_right_eq_insert_Ico (show 1 ≤ xs.length + 1 by omega)]
    exact ⟨rfl, rfl⟩

namespace Round

def op (u : Fin (m+1)) := m + 1 + u.val
def prior (m : Nat) : View := Finset.Ico 1 (m+1)

structure Complete (tr : Transcript (Fin (m+1))) (k : Nat) : Prop where
  predicate : BeePred tr.dag k tr.log
  total : challengeCount tr.log = m+1
  updated : ∀ u, Query.update u (op u) ∈ tr.log
  challenged : ∀ u, ∃ c, Query.challenge u c (op u) ∈ tr.log
  parents : ∀ u : Fin (m+1), tr.dag.past (op u) = prior m
  concurrent : ∀ u v : Fin (m+1), u ≠ v → Concurrent tr.dag (op u) (op v)

variable (J : Public.Inputs (Fin (m+1)) P) (g : Public.Group (Fin (m+1)) P)

theorem all_safe (dag : DAG) : BeePred dag k (allLog k J g) := by
  intro _ _ _ _ u s h
  rcases List.mem_append.mp h with first | second
  · exact False.elim (((record_kind J k _ _ (initial_setup _ _) _ first).2 u s) rfl)
  · exact False.elim (no_compromise J g u _ s second)

theorem all_count : challengeCount (allLog k J g) = m+1 := by
  have start : (record J k (none, ∅) (setup 0 (guests m))).countP Query.isChallenge = 0 := by
    apply List.countP_eq_zero.mpr
    intro q h
    rw [(record_kind J k _ _ (initial_setup _ _) _ h).1]
    decide
  rw [allLog, challengeCount, List.countP_append, start, Nat.zero_add, ← challengeCount, count,
    List.length_finRange]

theorem complete (joined : Joined 0 (guests m) g) (state : feed J k (none, ∅)
    (setup 0 (guests m)) = (some g, ∅)) {tr : Transcript (Fin (m+1))}
    (dag : tr.dag = (finalGroup J g (List.finRange (m+1))).net.dag)
    (calls : tr.log = allLog k J g) : Complete tr k := by
  have setup := setup_span J k (nodup m)
  rw [state, size] at setup
  have range : g.seen = prior m := setup.1
  have rank : g.rank = m+1 := setup.2
  have detail (a : Fin (m+1)) : tr.dag.past (op a) = prior m ∧ op a ∉ prior m ∧
      Query.update a (op a) ∈ tr.log ∧ ∃ c, Query.challenge a c (op a) ∈ tr.log := by
    have h := (waiting g joined).addressed J (List.mem_finRange a)
    dsimp only at h
    rw [rank, List.idxOf_finRange, range] at h
    obtain ⟨parents, out, up, c, read⟩ := h
    rw [dag, calls]
    exact ⟨parents, out, List.mem_append_right _ up, c, List.mem_append_right _ read⟩
  refine ⟨by rw [calls]; exact all_safe _ _ _ _, by rw [calls, all_count],
    fun a ↦ (detail a).2.2.1, fun a ↦ (detail a).2.2.2, fun a ↦ (detail a).1, ?_⟩
  intro u v ne
  rw [Concurrent, (detail u).1, (detail v).1]
  exact ⟨fun e ↦ ne (Fin.ext (Nat.add_left_cancel e)), (detail u).2.1, (detail v).2.1⟩

theorem run_safe {Ω : Type} (D : Data (Fin (m+1)) Ω P n) (guess : Judge (Fin (m+1)) P n)
    (ω : Ω) (tape : Nat → Bits n) (w : Nat → Bool) :
    Complete (D.controller.source.game.run (player guess) k w (ω, tape)) k := by
  let H := D.publicInputs ω
  obtain ⟨b, state, joined, _⟩ := start H k
  have eq : Public.visible (D.controller.source.game.run (player guess) k w (ω, tape)) =
      result k H b guess (D.rootOutput ω) (Controller.schedule w tape) := by
    rw [← D.controller.tree_eval k ω (player guess) tape w,
      ← Public.mapResult_eval Public.visible, ← D.tree_project]
    exact execute k H b guess _ _ state joined
  exact complete k H b joined state (congrArg Transcript.dag eq) (congrArg Transcript.log eq)

end Round
end Proofs.BeeKEM.Security.Live.Wave

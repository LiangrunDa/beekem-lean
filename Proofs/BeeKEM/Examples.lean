module

public import Proofs.BeeKEM.Appendix
public import Proofs.BeeKEM.Correctness
public import Proofs.BeeKEM.Removal

@[expose] public section

namespace Proofs.BeeKEM.Examples

open Appendix

def graph : DAG where
  past i := if i = 0 then ∅ else {0}
  ranked := by
    intro i j h
    by_cases hj : j = 0 <;> simp_all
    omega
  trans := by
    intro i j h
    by_cases hj : j = 0 <;> simp_all

def initial : Tree Bool model := .createGroup false 0

def events : Nat → Action Bool model
  | 0 => .add false true 1
  | 1 => .update false (tape 2)
  | _ => .update true (tape 10)

def net : Network Bool model where
  dag := graph
  creator := false
  initial := 0
  msg i := (events i).send keys (if i = 0 then initial else pair 0 1)

def seen : View := {0, 1, 2}

theorem closed : net.dag.Closed seen := by
  intro i _
  change (if i = 0 then (∅ : View) else {0}) ⊆ seen
  split <;> simp [seen]

theorem pair_replayed : net.materialize {0} = pair (P := model) 0 1 := by
  have h : net.dag.atEvent 0 = {0} := by simp [net, DAG.atEvent, graph]
  rw [← h, net.at_event]
  have e : net.dag.past 0 = ∅ := rfl
  rw [e, net.start]
  rfl

theorem before (i : Nat) :
    net.materialize (net.dag.past i) = if i = 0 then initial else pair 0 1 := by
  change net.materialize (if i = 0 then ∅ else {0}) = _
  split
  · exact net.start
  · exact pair_replayed

theorem honest : net.Honest keys events seen := by
  intro i hi
  rw [before]
  refine ⟨?_, rfl⟩
  simp [seen] at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨⟨0, rfl⟩, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

theorem good : net.Ok keys events seen := fun _ _ e _ ↦ model_ok e

theorem example_correct : net.Correct keys events seen :=
  Network.correctness closed honest good

theorem fork : net.dag.Fork seen := by
  have hf := net.dag.fork_of_concurrent (a := 1) (b := 2)
    (by simp [net, graph]) (by simp [net, graph]) (by decide)
  have eq : net.dag.atEvent 1 ∪ net.dag.atEvent 2 = seen := by
    ext j
    simp [net, DAG.atEvent, graph, seen]
    tauto
  rwa [eq] at hf

theorem healed : (net.materialize seen).secret keys = none := Network.no_secret keys fork

theorem bob_two :
    net.recover seen 1 true (net.wallet keys seen true (.last 2)) = some 6 := by
  have hi : 1 ∈ seen := by simp [seen]
  have he : events 1 = .update false (tape 2) := rfl
  have hb : (net.materialize (net.dag.past 1)).Member true := by
    rw [before]
    exact ⟨1, rfl⟩
  have recent : (net.issued seen true).card ≤ 2 := by decide
  have ht := Network.full_window_cuc closed honest good hi he hb recent
  rw [before] at ht
  exact ht

theorem bob_one : net.recover seen 1 true (net.wallet keys seen true (.last 1)) = none := by
  have issued : net.issued seen true = {3, 1} := by decide
  have hs : (net.issued seen true).sort (· ≥ ·) = [3, 1] := by
    rw [issued, Finset.sort_insert _ (by simp) (by decide), Finset.sort_singleton]
  rw [Network.recover, Network.historical_eq closed (by simp [seen]), before]
  simp only [Network.wallet, Network.archive, Retention.keep, hs]
  rfl

theorem concurrent_versions :
    ∃ l r a b, net.materialize seen = .node l r [a, b] ∧ a.pk = 14 ∧ b.pk = 6 := by
  have prev : net.dag.prior seen = {0} := by decide
  have batch : net.dag.batch seen = {1, 2} := by decide
  have payload : net.payload seen = [net.msg 1, net.msg 2] := by
    rw [Network.payload, batch, Finset.sort_insert _ (by simp) (by decide), Finset.sort_singleton]
    rfl
  rw [Network.at_fork fork, prev, payload, pair_replayed]
  exact ⟨_, _, _, _, rfl, rfl, rfl⟩

theorem next_update :
    let t := net.materialize seen
    ∀ x, Access keys (t.update keys false (tape 20)) x (keys.sk ((tape 20).key t.depth)) := by
  intro t x
  have mem (u : Bool) : t.Member u := by
    rw [show t = net.materialize seen from rfl, Network.fork_membership fork]
    have prev : net.dag.prior seen = {0} := by decide
    have batch : net.dag.batch seen = {1, 2} := by decide
    rw [prev, batch, pair_replayed]
    refine ⟨.inl ?_, ?_⟩
    · cases u
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · simp [net, events, Action.send, Message.Removes]
  obtain ⟨p, hp⟩ := mem x
  have hup := Network.resume (τ := tape 20) closed honest good fork (mem false)
    (fun e _ ↦ model_ok e)
  exact ⟨_, by rw [Tree.key_update (mem false), hp]; split <;> rfl, hup.2.2 x p hp⟩

def first : List (Action Bool model) := [.add false true 1, .update false (tape 2)]

def later : List (Action Bool model) :=
  first ++ [.remove false true, .update false (tape 10)]

theorem removal_run :
    Trace.legal keys initial later ∧ Trace.Fresh keys false 0 later ∧
      (Trace.run keys initial first).decryptSecret true 1 = some 6 ∧
      (Trace.run keys initial later).decryptSecret false 10 = some 14 ∧
      (Trace.run keys initial later).root = some 14 ∧
      ¬ Derives (Trace.generated keys false 0 later) (Trace.versions keys initial later)
        true 14 := by
  have hl : Trace.legal keys initial later :=
    ⟨⟨⟨0, rfl⟩, rfl⟩, ⟨0, rfl⟩, ⟨⟨2, rfl⟩, ⟨1, rfl⟩⟩, ⟨2, rfl⟩, trivial⟩
  have hf : Trace.Fresh keys false 0 later := by
    change [0, 1, 6, 7, 4, 2, 14, 15, 12, 13, 10].Nodup
    decide
  refine ⟨hl, hf, rfl, rfl, rfl, ?_⟩
  exact Trace.remove_exclusion (as := first) (bs := [.update false (tape 10)])
    (u := false) hl hf (by simp [Action.Adds]) rfl

end Proofs.BeeKEM.Examples

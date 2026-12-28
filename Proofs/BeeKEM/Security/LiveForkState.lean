module

public import Proofs.BeeKEM.Security.LiveFork

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Fork

variable {P : Suite}

def seen : View := {3, 2, 1}

def graph : DAG where
  past i := if i = 2 ∨ i = 3 then {1} else ∅
  ranked := by
    intro i j h
    split at h
    · obtain rfl := Finset.mem_singleton.mp h
      omega
    · contradiction
  trans := by
    intro i j h
    split at h
    · obtain rfl := Finset.mem_singleton.mp h
      simp
    · contradiction

theorem fork : graph.Fork seen := by
  refine ⟨⟨1, by decide⟩, ?_⟩
  intro i hi
  simp [seen] at hi
  rcases hi with rfl | rfl | rfl <;> decide

theorem concurrent : Concurrent graph 2 3 := ⟨by decide, by decide, by decide⟩

variable (I : Public.Inputs Bool P) (k : Nat)

def messageB : Message Bool P :=
  .update true (I.patch true 3 (Pair.tree I)) ((Pair.tree I).direct true)

def entryB : Entry Bool P := ⟨3, true, {1}, messageB I⟩

def staged := (Pair.updated I).publish true (messageB I)

theorem staged_graph : (staged I).net.dag = graph := by
  have ext : ∀ a b : DAG, (∀ i, a.past i = b.past i) → a = b := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
    obtain rfl : f = g := funext h
    rfl
  apply ext
  intro i
  change (if i = 3 then (∅ : View) ∪ {1} else if i ∈ ({2, 1} : View) then
    (if i = 2 then ({1} : View) else if i ∈ ({1} : View) then
      (if i = 1 then ∅ else if i ∈ (∅ : View) then ∅ else ∅) else ∅) else ∅) = _
  by_cases a : i = 2 <;> by_cases b : i = 3 <;> simp [a, b, graph]

theorem staged_prior : (staged I).net.materialize {1} = Pair.tree I := by
  have sub : ({1} : View) ⊆ (Pair.updated I).seen := Finset.subset_insert _ _
  have prev := ((Pair.updated I).unchanged true (messageB I)).restrict sub
  exact prev.materialize.trans (Pair.update_tree I)

theorem merged_member (x : Bool) : ((staged I).net.materialize seen).Member x := by
  have forked : (staged I).net.dag.Fork seen := by rw [staged_graph]; exact fork
  apply (Network.fork_membership forked x).mpr
  constructor
  · left
    rw [staged_graph, show graph.prior seen = {1} by decide, staged_prior]
    cases x
    · exact ⟨I.initial false, rfl⟩
    · exact ⟨I.initial true, rfl⟩
  · rintro ⟨i, hi, removed⟩
    rw [staged_graph, show graph.batch seen = {2, 3} by decide] at hi
    simp at hi
    rcases hi with rfl | rfl <;> contradiction

theorem viewB : (staged I).inbox true = {3, 1} := by
  change insert 3 ((∅ : View) ∪ {1}) = _
  rw [Finset.empty_union]

theorem viewA : (staged I).inbox false = {2, 1} := rfl

theorem countB : (Pair.updated I).count true = 0 := by
  have events : (Pair.updated I).seen.filter
      (fun i ↦ (Pair.updated I).author i = true) = ∅ := by
    change Finset.filter _ ({2, 1} : View) = _
    rw [Finset.filter_insert, Finset.filter_singleton]
    rfl
  rw [Public.Group.count, Public.Group.sent, events, List.length_reverse, Finset.length_sort]
  rfl

theorem indexA : (staged I).index false 3 = some 2 := by
  have events : (staged I).seen.filter (fun i ↦ (staged I).author i = false) = {2, 1} := by
    change Finset.filter _ ({3, 2, 1} : View) = _
    simp only [Finset.filter_insert, Finset.filter_singleton]
    rfl
  have sent : (staged I).sent false = [1, 2] := by
    rw [Public.Group.sent, events, Finset.sort_insert _ (by simp) (by decide),
      Finset.sort_singleton]
    rfl
  rw [Public.Group.index, sent]
  rfl

theorem indexB : (staged I).index true 1 = some 3 := by
  have events : (staged I).seen.filter (fun i ↦ (staged I).author i = true) = {3} := by
    change Finset.filter _ ({3, 2, 1} : View) = _
    simp only [Finset.filter_insert, Finset.filter_singleton]
    rfl
  have sent : (staged I).sent true = [3] := by
    rw [Public.Group.sent, events, Finset.sort_singleton]
    rfl
  rw [Public.Group.index, sent]
  rfl

theorem seenA : 2 ∈ (staged I).seen := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
theorem seenB : 3 ∈ (staged I).seen := Finset.mem_insert_self _ _

def first := (staged I).receive true 2 (seenA I)
def merged := (first I).receive false 3 (seenB I)

theorem receivedB : (first I).inbox true = seen := by
  change (staged I).merge true 2 true = _
  rw [Public.Group.merge, ite_eq_left rfl, viewB, staged_graph]
  decide

theorem receivedA : (merged I).inbox false = seen := by
  change (staged I).merge false 3 false = _
  rw [Public.Group.merge, ite_eq_left rfl, viewA, staged_graph]
  decide

theorem converge (x : Bool) :
    (merged I).inbox x = seen ∧ (merged I).tree x = (staged I).net.materialize seen := by
  have eq : (merged I).inbox x = seen := by
    cases x
    · exact receivedA I
    · exact receivedB I
  exact ⟨eq, by rw [Public.Group.tree, eq]; rfl⟩

theorem readyB : (staged I).ready true 2 = true := by
  have mem := Option.isSome_iff_exists.mpr (merged_member I true)
  have joined : (staged I).merge true 2 true = seen := receivedB I
  unfold Public.Group.ready
  rw [joined, mem, viewB, staged_graph]
  rfl

theorem readyA : (first I).ready false 3 = true := by
  have mem := Option.isSome_iff_exists.mpr (merged_member I false)
  have joined : (staged I).merge false 3 false = seen := receivedA I
  change (staged I).ready false 3 = _
  unfold Public.Group.ready
  rw [joined, mem, viewA, staged_graph]
  rfl

theorem publish_step :
    I.plain k (some (Pair.updated I), ∅) (.update true) =
      ⟨(some (staged I), ∅), .inl (.published 1 (entryB I)), 3, seen, false⟩ := by
  have step : I.process k (some (Pair.updated I)) (.update true) =
      (Pair.updated I).issue true (messageB I) := by
    rw [Public.Inputs.process, priorB]
    rfl
  simp only [Public.Inputs.plain, step, Public.Group.issue, countB]
  have old : (Pair.updated I).inbox true = {1} := by
    change (∅ : View) ∪ {1} = _
    rw [Finset.empty_union]
  change Answer.mk (some (staged I), ∅)
    (Sum.inl (β := Option (Public.Root Bool P))
      (Reply.published 1 ⟨3, true, (Pair.updated I).inbox true, messageB I⟩)) 3 seen false = _
  rw [old]
  rfl

theorem receiveB_step :
    I.plain k (some (staged I), ∅) (.deliver false 3 true) =
      ⟨(some (first I), ∅), .inl (.delivered 2), 2, seen, false⟩ := by
  have step : (staged I).deliver false 3 true =
      ⟨some (first I), .delivered 2, 2, seen, false⟩ := by
    rw [Public.Group.deliver, indexA]
    dsimp only
    rw [dite_eq_left (seenA I), ite_eq_left (readyB I)]
    exact congrArg (fun s ↦ Answer.mk (some (first I)) (Reply.delivered 2) 2 s false)
      (receivedB I)
  simp only [Public.Inputs.plain, Public.Inputs.process, step]

theorem receiveA_step :
    I.plain k (some (first I), ∅) (.deliver true 1 false) =
      ⟨(some (merged I), ∅), .inl (.delivered 3), 3, seen, false⟩ := by
  have idx : (first I).index true 1 = some 3 := indexB I
  have mem : 3 ∈ (first I).seen := seenB I
  have step : (first I).deliver true 1 false =
      ⟨some (merged I), .delivered 3, 3, seen, false⟩ := by
    rw [Public.Group.deliver, idx]
    dsimp only
    rw [dite_eq_left mem, ite_eq_left (readyA I)]
    exact congrArg (fun s ↦ Answer.mk (some (merged I)) (Reply.delivered 3) 3 s false)
      (receivedA I)
  simp only [Public.Inputs.plain, Public.Inputs.process, step]

theorem lookupA : (merged I).root false 3 = some (rootA I) := by
  change (staged I).root false 3 = _
  rw [Public.Group.root, indexA, Option.bind_some, staged_graph,
    show graph.past 2 = {1} from rfl, staged_prior]
  rfl

theorem lookupB : (merged I).root true 1 = some (rootB I) := by
  change (staged I).root true 1 = _
  rw [Public.Group.root, indexB, Option.bind_some, staged_graph,
    show graph.past 3 = {1} from rfl, staged_prior]
  rfl

theorem fetchA :
    Public.fetch (some (merged I), ∅) false 3 =
      ⟨(some (merged I), {(false, 3)}), .inr (some (rootA I)), 2, seen, false⟩ := by
  have idx : (merged I).index false 3 = some 2 := indexA I
  simp only [Public.fetch, Public.read, Finset.notMem_empty, ↓reduceIte,
    Option.bind_some, lookupA, idx]
  rfl

theorem fetchB :
    Public.fetch (some (merged I), {(false, 3)}) true 1 =
      ⟨(some (merged I), {(true, 1), (false, 3)}), .inr (some (rootB I)), 3, seen, false⟩ := by
  have idx : (merged I).index true 1 = some 3 := indexB I
  simp only [Public.fetch, Public.read, Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false,
    false_and, ↓reduceIte, Option.bind_some, lookupB, idx]
  rfl

end Proofs.BeeKEM.Security.Live.Fork

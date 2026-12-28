module

public import Proofs.BeeKEM.Security.LiveSingleMatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Pair

open IdealSecret

abbrev Response (P : Suite) (n : Nat) := Controller.Reply n (Reply Bool P)

abbrev Judge (P : Suite) (n : Nat) :=
  Response P n → Response P n → Response P n → Response P n → Response P n → Response P n → Bool

variable {P : Suite} {n : Nat}

def player (guess : Judge P n) : Game.Player Bool (Response P n) :=
  fun hello ↦
    .ask (.create false []) fun create ↦
    .ask (.add false true) fun add ↦
    .ask (.deliver false 2 true) fun delivered ↦
    .ask (.update false) fun update ↦
    .ask (.challenge false 3) fun answer ↦
    .stop (guess hello create add delivered update answer)

theorem bound (guess : Judge P n) : Game.QueryBound (player guess) 5 :=
  fun _ _ _ _ _ _ ↦ trivial

variable (I : Public.Inputs Bool P) (k : Nat)

def tree : Tree Bool P :=
  (Tree.createGroup false (I.initial false)).addMember true (I.initial true)

theorem shape : tree I = .node (.node (.leaf false (I.initial false))
    (.leaf true (I.initial true)) []) (.node .empty .empty []) [] := rfl

theorem depth : (tree I).depth = 2 := rfl

def root : Public.Root Bool P := ⟨false, 2, tree I⟩

def start := Public.Group.create (P := P) false (I.initial false)

def invite := (start I).publish false (.add true (I.initial true))

theorem invite_mem : 1 ∈ (invite I).seen := Finset.mem_insert_self _ _

def joined := (invite I).receive true 1 (invite_mem I)

def message : Message Bool P :=
  .update false (I.patch false 2 (tree I)) ((tree I).direct false)

def updated := (joined I).publish false (message I)

theorem start_tree : (start I).tree false = .createGroup false (I.initial false) := by
  change (start I).net.materialize ∅ = _
  rw [Network.start]
  rfl

theorem invite_tree : (invite I).net.materialize {1} = tree I := by
  have event : (invite I).net.dag.atEvent 1 = {1} := rfl
  have past : (invite I).net.dag.past 1 = ∅ := rfl
  rw [← event, Network.at_event, past, Network.start]
  rfl

theorem ready : (invite I).ready true 1 = true := by
  have merged : (invite I).merge true 1 true = {1} := by
    change (∅ : View) ∪ ({1} : View) = _
    rw [Finset.empty_union]
  unfold Public.Group.ready
  rw [merged, invite_tree]
  rfl

theorem joined_tree : (joined I).tree false = tree I := invite_tree I

theorem update_tree :
    (updated I).net.materialize ((updated I).net.dag.past 2) = tree I := by
  have prev : (updated I).net.dag.past 2 = {1} := rfl
  have sub : ({1} : View) ⊆ (joined I).seen := Finset.Subset.refl _
  rw [prev]
  exact (((joined I).unchanged false (message I)).restrict sub).materialize.trans (invite_tree I)

theorem index_add : (invite I).index false 2 = some 1 := by
  have set : (invite I).seen.filter (fun i ↦ (invite I).author i = false) = {1} := by
    change Finset.filter _ ({1} : View) = _
    rw [Finset.filter_singleton]
    rfl
  have sent : (invite I).sent false = [1] := by
    rw [Public.Group.sent, set, Finset.sort_singleton]
    rfl
  rw [Public.Group.index, sent]
  rfl

theorem index_update : (updated I).index false 3 = some 2 := by
  have set : (updated I).seen.filter (fun i ↦ (updated I).author i = false) = {2, 1} := by
    change Finset.filter _ ({2, 1} : View) = _
    rw [Finset.filter_insert, Finset.filter_singleton]
    rfl
  have sent : (updated I).sent false = [1, 2] := by
    rw [Public.Group.sent, set, Finset.sort_insert _ (by simp) (by decide),
      Finset.sort_singleton]
    rfl
  rw [Public.Group.index, sent]
  rfl

theorem count_start : (start I).count false = 1 := by
  simp [Public.Group.count, Public.Group.sent, Public.Group.base, start, Public.Group.create]

theorem count_joined : (joined I).count false = 2 := by
  have set : (joined I).seen.filter (fun i ↦ (joined I).author i = false) = {1} := by
    change Finset.filter _ ({1} : View) = _
    rw [Finset.filter_singleton]
    rfl
  rw [Public.Group.count, Public.Group.sent, set, List.length_reverse, Finset.length_sort]
  rfl

def inviteMessage : Entry Bool P := ⟨1, false, ∅, .add true (I.initial true)⟩
def updateMessage : Entry Bool P := ⟨2, false, {1}, message I⟩

theorem create_step :
    I.plain k (none, ∅) (.create false []) =
      ⟨(some (start I), ∅), .inl (.created false (I.initial false)), 0, ∅, false⟩ := rfl

theorem add_step :
    I.plain k (some (start I), ∅) (.add false true) =
      ⟨(some (invite I), ∅), .inl (.published 2 (inviteMessage I)), 1, {1}, false⟩ := by
  have step : I.process k (some (start I)) (.add false true) =
      (start I).issue false (.add true (I.initial true)) := by
    rw [Public.Inputs.process, start_tree]
    rfl
  simp only [Public.Inputs.plain, step, Public.Group.issue, count_start]
  rfl

theorem deliver_step :
    I.plain k (some (invite I), ∅) (.deliver false 2 true) =
      ⟨(some (joined I), ∅), .inl (.delivered 1), 1, (joined I).inbox true, false⟩ := by
  have step : (invite I).deliver false 2 true =
      ⟨some (joined I), .delivered 1, 1, (joined I).inbox true, false⟩ := by
    rw [Public.Group.deliver, index_add]
    dsimp only
    rw [dite_eq_left (invite_mem I), ite_eq_left (ready I)]
    rfl
  simp only [Public.Inputs.plain, Public.Inputs.process, step]

theorem update_step :
    I.plain k (some (joined I), ∅) (.update false) =
      ⟨(some (updated I), ∅), .inl (.published 3 (updateMessage I)), 2, {2, 1}, false⟩ := by
  have step : I.process k (some (joined I)) (.update false) =
      (joined I).issue false (message I) := by
    rw [Public.Inputs.process, joined_tree]
    rfl
  simp only [Public.Inputs.plain, step, Public.Group.issue, count_joined]
  rfl

theorem challenge_step :
    I.plain k (some (updated I), ∅) (.challenge false 3) =
      ⟨(some (updated I), {(false, 3)}), .inr (some (root I)), 2, {2, 1}, false⟩ := by
  have read : (updated I).root false 3 = some (root I) := by
    rw [Public.Group.root, index_update, Option.bind_some, update_tree]
    rfl
  simp only [Public.Inputs.plain, Public.fetch, Public.read, Finset.notMem_empty,
    ↓reduceIte, Option.bind_some, read, index_update]
  rfl

variable (guess : Judge P n)

theorem single : I.Single k (player guess) false 2 (tree I) := by
  refine ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨?_, fun _ ↦ ⟨trivial, fun _ ↦ trivial⟩⟩⟩⟩⟩
  rw [create_step]
  dsimp only
  rw [add_step]
  dsimp only
  rw [deliver_step]
  change (((joined I).tree false).key false).isSome = true →
    Public.Root.mk false (joined I).rank ((joined I).tree false) = root I
  intro _
  rw [joined_tree]
  rfl

def log : List (Query Bool) :=
  [.create false 0, .add false true 1, .deliver false 2 true,
    .update false 2, .challenge false 3 2]

theorem safe (dag : DAG) : BeePred dag k log := by simp [BeePred, log]

def result (z : Bits n) : Transcript Bool where
  dag := (updated I).net.dag
  log := log
  guess := guess (.inl (.ready I.initial)) (.inl (.created false (I.initial false)))
    (.inl (.published 2 (inviteMessage I))) (.inl (.delivered 1))
    (.inl (.published 3 (updateMessage I))) (.inr (some z))
  autoWin := false

theorem program :
    I.tree (player guess) k =
      .ask (root I) 0 (fun z ↦ .stop (result I guess z)) := by
  simp only [Public.Inputs.tree, player, Public.Inputs.script, create_step, add_step,
    deliver_step, update_step, challenge_step, Public.reading]
  rfl

theorem continuation (f : Public.Root Bool P → Bits n) (t : Nat → Bits n) :
    ((I.tree (player guess) k).fill f).continuation 1 t = some (result I guess) := by
  rw [program]
  rfl

variable {Ω : Type} (D : Data Bool Ω P n) (ω : Ω) (t : Nat → Bits n)

theorem target :
    D.targetRoot ω k (player guess) 1 t = some (root (D.publicInputs ω)) := by
  rw [Data.targetRoot, program]
  rfl

theorem value :
    (D.controller.tree (player guess) k ω).value 1 t =
      some (D.rootOutput ω (root (D.publicInputs ω))) := by
  rw [D.target_value, target, Option.map_some]

theorem resume (pad : Bits n) :
    ((D.controller.tree (player guess) k ω).continuation 1 t).map
        (fun next z ↦ Public.visible (next z)) = some (result (D.publicInputs ω) guess) := by
  rw [← D.public_continuation _ _ _ _ pad, continuation]

end Proofs.BeeKEM.Security.Live.Pair

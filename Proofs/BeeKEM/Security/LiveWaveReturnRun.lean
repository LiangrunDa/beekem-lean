module

public import Proofs.BeeKEM.Security.LiveWaveReturnStep
public import Proofs.BeeKEM.Security.LiveWaveRoomFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave.Return

open IdealSecret

variable {P : Suite} {m n : Nat} (x : Fin (m+1)) (guess : Round.Judge (Fin (m+1)) P n)

def tail : Tail (Fin (m+1)) P n :=
  fun h ↦
    .ask (.remove 0 x) fun rem ↦
    .ask (.add 0 x) fun add ↦
    .ask (.deliver 0 (m+3) x) fun received ↦
      Round.requests guess [x] (h ++ [rem, add, received])

theorem policy (room : 1 ≤ Room.spare m) : Room.Policy m (tail x guess) := by
  intro h
  refine ⟨trivial, Nat.zero_le _, fun _ ↦ ⟨trivial, room, fun _ ↦
    ⟨trivial, Nat.zero_le _, fun _ ↦ ⟨trivial, Nat.zero_le _, ?_⟩⟩⟩⟩
  rintro (reply | _)
  · cases reply with
    | published => exact ⟨trivial, Nat.zero_le _, fun _ ↦ trivial⟩
    | _ => trivial
  · trivial

theorem five : ∀ h, (tail x guess h).Within 5 := by
  intro h _ _ _
  exact Round.within guess [x] _

theorem multi (I : Public.Inputs (Fin (m+1)) P) (k : Nat) (room : 1 ≤ Room.spare m) :
    I.Multi k (player (tail x guess)) (fun p ↦ p.tree.depth = Nat.clog 2 (m+2)) :=
  Room.multi I k (policy x guess room)

theorem bound : Game.QueryBound (player (tail x guess)) (capacity m 5 + 1) :=
  total_bound (five x guess)

variable (I : Public.Inputs (Fin (m+1)) P) (k : Nat) (b : Public.Group (Fin (m+1)) P)

def log : List (Query (Fin (m+1))) :=
  let d := removed 0 x b
  let g := back I 0 x b
  record I k (none, ∅) (setup 0 (guests m)) ++
    [.remove 0 x b.rank, .add 0 x d.rank, .deliver 0 (m+3) x, .update x g.rank,
      .challenge x (g.count x + 1) g.rank]

def history (z : Bits n) :=
  let d := removed 0 x b
  let g := back I 0 x b
  let h := answers I k (none, ∅) (setup 0 (guests m)) [.inl (.ready I.initial)]
  let hs : List (Response (Fin (m+1)) P n) :=
    [.inl (.published (b.count 0 + 1) (d.entry b.rank)),
      .inl (.published (d.count 0 + 1) ((restored I 0 x b).entry d.rank)),
      .inl (.delivered d.rank)]
  (h ++ hs) ++ [.inl (.published (g.count x + 1) (Round.entry I g x)), .inr (some z)]

def result (z : Bits n) : Transcript (Fin (m+1)) :=
  ⟨(Round.post I (back I 0 x b) x).net.dag, log x I k b, guess (history x I k b z), false⟩

theorem program (ne : x ≠ 0) (joined : Joined 0 (guests m) b)
    (state : feed I k (none, ∅) (setup 0 (guests m)) = (some b, ∅)) :
    I.tree (player (tail x guess)) k =
      .ask (Round.address (back I 0 x b) x) 0 fun z ↦ .stop (result x guess I k b z) := by
  have mem := (List.mem_cons.mp (everyone x)).resolve_left ne
  have delivery := receive_step I k joined mem ne
  rw [size] at delivery
  have post := waiting I (x := x) joined
  rw [Public.Inputs.tree, player, play, perform_script I k _ _ (initial_setup _ _), state]
  simp only [tail, Public.Inputs.script, remove_step I k joined mem ne, add_step I k joined ne,
    delivery, Public.reading, Round.requests, post.publish I k, post.challenge I k]
  rfl

theorem safe (dag : DAG) : BeePred dag k (log x I k b) := by
  intro _ _ _ _ u s h
  rcases List.mem_append.mp h with first | second
  · exact False.elim (((record_kind I k _ _ (initial_setup _ _) _ first).2 u s) rfl)
  · simp at second

variable {Ω : Type} (D : Data (Fin (m+1)) Ω P n) (ω : Ω) (t : Nat → Bits n) (w : Nat → Bool)

theorem run (ne : x ≠ 0) :
    let J := D.publicInputs ω
    ∃ g, g.rank = m+1 ∧
      Public.visible (D.controller.source.game.run (player (tail x guess)) k w (ω,t)) =
        result x guess J k g
          (if w 0 then D.rootOutput ω (Round.address (back J 0 x g) x) else t 0) := by
  let J := D.publicInputs ω
  obtain ⟨g, state, joined, _⟩ := start J k
  have extent := setup_span J k (nodup m)
  rw [state, size] at extent
  refine ⟨g, extent.2, ?_⟩
  rw [← D.controller.tree_eval k ω _ t w, ← Public.mapResult_eval Public.visible,
    ← D.tree_project, program x guess _ _ g ne joined state]
  rfl

theorem run_safe (ne : x ≠ 0) :
    let tr := D.controller.source.game.run (player (tail x guess)) k w (ω,t)
    BeePred tr.dag k tr.log ∧ Query.remove 0 x (m+1) ∈ tr.log ∧
      Query.add 0 x (m+2) ∈ tr.log ∧ Query.update x (m+3) ∈ tr.log ∧
      ∃ c, Query.challenge x c (m+3) ∈ tr.log := by
  obtain ⟨g, rank, eq⟩ := run x guess k D ω t w ne
  let J := D.publicInputs ω
  have rank₁ : (removed 0 x g).rank = m+2 := (nextId_insert g.seen).trans
    (congrArg (· + 1) rank)
  have rank₂ : (back J 0 x g).rank = m+3 := (nextId_insert (removed 0 x g).seen).trans
    (congrArg (· + 1) rank₁)
  have calls : (D.controller.source.game.run (player (tail x guess)) k w (ω,t)).log =
      log x J k g := congrArg Transcript.log eq
  dsimp only
  rw [calls]
  refine ⟨safe _ _ _ _ _, ?_⟩
  simp [log, rank, rank₁, rank₂]

theorem pair_room : 1 ≤ Room.spare 1 := by decide

theorem pair (D : Data (Fin 2) Ω P n) (guess : Round.Judge (Fin 2) P n) :
    let tr := D.controller.source.game.run (player (tail 1 guess)) k w (ω,t)
    (D.publicInputs ω).Multi k (player (tail 1 guess)) (fun p ↦ p.tree.depth = 2) ∧
      BeePred tr.dag k tr.log ∧ Query.remove 0 1 2 ∈ tr.log ∧
      Query.add 0 1 3 ∈ tr.log ∧ Query.update 1 4 ∈ tr.log ∧
      ∃ c, Query.challenge 1 c 4 ∈ tr.log := by
  have height := multi 1 guess (D.publicInputs ω) k pair_room
  rw [show Nat.clog 2 (1+2) = 2 by decide] at height
  exact ⟨height, run_safe 1 guess k D ω t w (by decide)⟩

end Proofs.BeeKEM.Security.Live.Wave.Return

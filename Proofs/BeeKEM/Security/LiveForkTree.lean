module

public import Proofs.BeeKEM.Security.LiveForkState

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Fork

open IdealSecret

variable {P : Suite} {n : Nat}

def history (I : Public.Inputs Bool P) : History P n :=
  [.inl (.ready I.initial), .inl (.created false (I.initial false)),
   .inl (.published 2 (Pair.inviteMessage I)), .inl (.delivered 1),
   .inl (.published 3 (Pair.updateMessage I)), .inl (.published 1 (entryB I)),
   .inl (.delivered 2), .inl (.delivered 3)]

def result (I : Public.Inputs Bool P) (guess : Judge P n) (a b : Bits n) : Transcript Bool :=
  ⟨graph, log, guess (history I ++ [.inr (some a), .inr (some b)]), false⟩

variable (I : Public.Inputs Bool P) (k : Nat) (guess : Judge P n)

theorem challengeA :
    I.plain k (some (merged I), ∅) (.challenge false 3) =
      ⟨(some (merged I), {(false, 3)}), .inr (some (rootA I)), 2, seen, false⟩ := fetchA I

theorem challengeB :
    I.plain k (some (merged I), {(false, 3)}) (.challenge true 1) =
      ⟨(some (merged I), {(true, 1), (false, 3)}), .inr (some (rootB I)), 3, seen, false⟩ :=
  fetchB I

theorem program :
    I.tree (player guess) k =
      .ask (rootA I) 0 fun a ↦ .ask (rootB I) 1 fun b ↦ .stop (result I guess a b) := by
  simp only [Public.Inputs.tree, player, adaptive, Public.Inputs.script, Pair.create_step,
    Pair.add_step, Pair.deliver_step, Pair.update_step, publish_step, receiveB_step,
    receiveA_step, challengeA, challengeB, Public.reading, result, ← staged_graph I]
  rfl

theorem accept (a b : Bits n) : Game.Accept k true (result I guess a b) ↔
    guess (history I ++ [.inr (some a), .inr (some b)]) = true :=
  and_iff_right (safe k graph)

variable {Ω : Type} (D : Data Bool Ω P n) (ω : Ω) (t : Nat → Bits n)

def secretA : Bits n := D.rootOutput ω (rootA (D.publicInputs ω))
def secretB : Bits n := D.rootOutput ω (rootB (D.publicInputs ω))

theorem targetA :
    D.targetRoot ω k (player guess) 1 t = some (rootA (D.publicInputs ω)) := by
  rw [Data.targetRoot, program]
  rfl

theorem targetB :
    D.targetRoot ω k (player guess) 2 t = some (rootB (D.publicInputs ω)) := by
  rw [Data.targetRoot, program]
  rfl

theorem valueA : (D.controller.tree (player guess) k ω).value 1 t = some (secretA D ω) := by
  rw [D.target_value, targetA, Option.map_some]
  rfl

theorem valueB : (D.controller.tree (player guess) k ω).value 2 t = some (secretB D ω) := by
  rw [D.target_value, targetB, Option.map_some]
  rfl

theorem run (w : Nat → Bool) :
    Public.visible (D.controller.source.game.run (player guess) k w (ω, t)) =
      result (D.publicInputs ω) guess
        (if w 0 then secretA D ω else t 0) (if w 1 then secretB D ω else t 1) := by
  rw [← D.controller.tree_eval k ω (player guess) t w,
    ← Public.mapResult_eval Public.visible, ← D.tree_project, program]
  rfl

theorem run_safe (w : Nat → Bool) :
    let tr := D.controller.source.game.run (player guess) k w (ω, t)
    BeePred tr.dag k tr.log ∧ Concurrent tr.dag 2 3 ∧ challengeCount tr.log = 2 := by
  have visible (tr : Transcript Bool) (a b : Bits n)
      (eq : Public.visible tr = result (D.publicInputs ω) guess a b) :
      BeePred tr.dag k tr.log ∧ Concurrent tr.dag 2 3 ∧ challengeCount tr.log = 2 := by
    have dag : tr.dag = graph := congrArg Transcript.dag eq
    have calls : tr.log = log := congrArg Transcript.log eq
    rw [dag, calls]
    exact ⟨safe k graph, concurrent, two_challenges⟩
  exact visible _ _ _ (run k guess D ω t w)

variable {q : Nat} (x : Position.Input Ω (Bits n) q) (pad : Bits n)

theorem select :
    Position.select (D.controller.tree (player guess) k) Public.visible pad x =
      if x.1 < q then
        (((D.publicInputs x.2.1).tree (player guess) k).fill
          (D.rootOutput x.2.1)).probe x.1 (Position.extend x.2.2 pad)
      else none := by
  rw [Position.select, D.tree_project, Public.mapResult_probe]
  rfl

theorem selectA (lt : 1 < q) (chosen : x.1 = 1) :
    Position.select (D.controller.tree (player guess) k) Public.visible pad x =
      some (secretA D x.2.1, fun z ↦ result (D.publicInputs x.2.1) guess z
        (secretB D x.2.1)) := by
  rw [select, program, chosen, ite_eq_left lt]
  rfl

theorem selectB (lt : 2 < q) (chosen : x.1 = 2) :
    Position.select (D.controller.tree (player guess) k) Public.visible pad x =
      some (secretB D x.2.1, fun z ↦ result (D.publicInputs x.2.1) guess
        (Position.extend x.2.2 pad 1) z) := by
  rw [select, program, chosen, ite_eq_left lt]
  rfl

theorem select_none (left : x.1 ≠ 1) (right : x.1 ≠ 2) :
    Position.select (D.controller.tree (player guess) k) Public.visible pad x = none := by
  apply D.multi_none (multi _ _ guess)
  rintro p (rfl | rfl)
  · exact left
  · exact right

end Proofs.BeeKEM.Security.Live.Fork

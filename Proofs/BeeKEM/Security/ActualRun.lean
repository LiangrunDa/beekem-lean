module

public import Proofs.BeeKEM.Security.ActualMove
public import Proofs.BeeKEM.Security.LiveNumbered

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

variable {U Ω T V : Type} {P : Suite} {n : Nat}

namespace Data

variable [DecidableEq U] (D : Data U Ω P n)
    (k i : Nat) (t : Nat → Bits n) (dummy z : Bits n)

theorem follows_moves (x : Ω) (y : Nat → Bits n)
    (s : Controller.State U (State U Ω P)) (j : Nat) (passed : Bool)
    (src : D.Sourced s.1) (seed : s.1.seed = x) (save : Transcript U → T)
    (a : Strategy U (Controller.Reply n (Reply U P)))
    (f : Public.Follows i t z y passed
      (((D.publicInputs x).script k (project s) j save a).fill (D.rootOutput x))) :
    D.SameMoves k i t dummy z (D.rootOutput x) (x, y) (fun _ ↦ false) j (s, j) passed a := by
  induction a generalizing s j passed save with
  | stop => trivial
  | ask r next ih =>
    subst x
    rw [Public.Inputs.script] at f
    dsimp only at f
    obtain ⟨b, move, rest⟩ := Public.Follows.step _ _ _ dummy _ _ _ _ _ _ _ f
    rw [SameMoves]
    dsimp only
    have state := (D.controller.plain_record k s.1.seed s j y (fun _ ↦ false) r).1
    have reply := D.transition_onTape k y s j r src
    unfold Controller.transition at state reply
    rw [state, reply]
    refine ⟨b, move, ?_⟩
    have prog := D.plain_progress s k r
    rw [D.plain_state s k r src] at rest
    exact ih _ _ _ b (prog.sourced src) prog.seed _ rest

theorem actual_run (A : Game.Player U (Controller.Reply n (Reply U P)))
    (x : Ω) {a : Bits n → Transcript U}
    (hit : (D.controller.tree A k x).continuation i t = some a) :
    ∃ y : Nat → Bits n,
      D.LinesUp k i t dummy z (D.rootOutput x) (x, y) (fun _ ↦ false) A ∧
      D.controller.source.game.run A k (fun _ ↦ false) (x, y) = a z := by
  have obs : Public.observe i t z false (D.controller.tree A k x) = some (a z) := by
    simp [Public.observe, hit]
  obtain ⟨y, follows, result⟩ := Public.actualTape (D.numbered.tree_once A k x)
    (D.controller.tree_fresh k x A) (by simp) obs
  refine ⟨y, ?_, ?_⟩
  · have f := follows.map Public.visible
    rw [← D.tree_project x k A] at f
    exact D.follows_moves k i t dummy z x y (⟨x, none⟩, ∅) 0 false (D.empty_sourced x) rfl
      id (A (.inl (.ready (D.initial x)))) f
  · rw [← D.controller.tree_eval k x A y (fun _ ↦ false)]
    exact result

end Data

end Proofs.BeeKEM.Security.Live

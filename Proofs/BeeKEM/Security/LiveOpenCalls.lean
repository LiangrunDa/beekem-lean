module

public import Proofs.BeeKEM.Security.LiveOpen
public import Proofs.BeeKEM.Security.LiveMultiCalls

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

open SingleChallenge IdealSecret

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
    (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    {roots : Public.Root U P → Prop} {give : U → P.PK → Prop}

theorem finish_open (j : Nat) (st : Controller.State U (State U Ω P) × Nat)
    (a : Strategy U (Controller.Reply n (Reply U P)))
    (src : D.Sourced st.1.1) (seed : st.1.1.seed = ω.1)
    (history : Public.Covered st.1.1.project roots)
    (limit : (D.publicInputs ω.1).FollowsOpen k roots give (project st.1) a) :
    Public.Covered (D.controller.source.game.finish k ω w j st a).1.1.project roots := by
  induction a generalizing st j with
  | stop => exact history
  | ask r _ ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    have progress := D.call_progress k ω st r v
    have current := limit.1.covered (s := project st.1) history
    have tail := limit.2 ans.reply
    rw [D.call_state k ω st r v src seed] at current tail
    exact ih ans.reply (j + r.cost) ans.state (progress.sourced src)
      (progress.seed.trans seed) current tail

variable {A : Game.Player U (Controller.Reply n (Reply U P))}

theorem open_covered (many : (D.publicInputs ω.1).OpenMulti k A roots give) :
    Public.Covered (D.controller.source.game.finalState A k w ω).1.1.project roots :=
  D.finish_open k ω w 0 (D.controller.source.game.init k ω).1
    (A (D.controller.source.game.init k ω).2)
    (D.empty_sourced ω.1) rfl (Public.covered_none _) many

theorem open_update (many : (D.publicInputs ω.1).OpenMulti k A roots give)
    {i : Nat} {v : U} {τ : Tape P}
    (seen : i ∈ (D.controller.final A k w ω).seen)
    (up : (D.controller.final A k w ω).ops i = .update v τ) :
    let y := D.controller.final A k w ω
    roots ⟨v, i, y.net.materialize (y.net.dag.past i)⟩ ∧ τ = D.tape ω.1 v i :=
  ⟨D.covered_update (D.open_covered k ω w many) seen up, D.final_tape k ω w A seen up⟩

theorem open_calls (many : (D.publicInputs ω.1).OpenMulti k A roots give)
    {e : Trial P} (he : e ∈ (D.controller.final A k w ω).calls) :
    ∃ p, roots p ∧ e ∈ (p.tree.plan (D.keys ω.1) p.author (D.tape ω.1 p.author p.op)).checks := by
  let y := D.controller.final A k w ω
  obtain ⟨i, mem, call⟩ := List.mem_flatMap.mp he
  have hi : i ∈ y.seen := (Finset.mem_sort _).mp mem
  change e ∈ (y.ops i).checks y.keys (y.net.materialize (y.net.dag.past i)) at call
  cases eq : y.ops i with
  | update v τ =>
    obtain ⟨covered, tape⟩ := D.open_update k ω w many hi eq
    have keys : y.keys = D.keys ω.1 := (D.final_sourced k ω w A).1
    rw [eq, tape, keys] at call
    exact ⟨_, covered, call⟩
  | _ => simp [eq, Action.checks] at call

theorem open_correct (many : (D.publicInputs ω.1).OpenMulti k A roots give)
    (ok : ∀ p, roots p → (p.tree.plan (D.keys ω.1) p.author (D.tape ω.1 p.author p.op)).Ok) :
    (D.controller.final A k w ω).Correct ∧
      (D.controller.source.game.run A k w ω).autoWin = false := by
  apply D.final_correct
  intro e he
  obtain ⟨p, valid, included⟩ := D.open_calls k ω w many he
  exact ok p valid e included

end Proofs.BeeKEM.Security.Live.Data

module

public import Proofs.BeeKEM.Security.LiveMultiMatch
public import Proofs.BeeKEM.Security.LiveSingleCalls

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

open SingleChallenge IdealSecret

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
  (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  {roots : Public.Root U P → Prop}

theorem finish_covered (j : Nat) (st : Controller.State U (State U Ω P) × Nat)
    (a : Strategy U (Controller.Reply n (Reply U P)))
    (src : D.Sourced st.1.1) (seed : st.1.1.seed = ω.1)
    (history : Public.Covered st.1.1.project roots)
    (limit : (D.publicInputs ω.1).FollowsRoots k roots (project st.1) a) :
    Public.Covered (D.controller.source.game.finish k ω w j st a).1.1.project roots := by
  induction a generalizing st j with
  | stop => exact history
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    have progress := D.call_progress k ω st r v
    have current := (D.publicInputs ω.1).plain_covered k (s := project st.1) history limit.1
    have tail := limit.2 ans.reply
    rw [D.call_state k ω st r v src seed] at current tail
    exact ih ans.reply (j + r.cost) ans.state (progress.sourced src)
      (progress.seed.trans seed) current tail

theorem covered_update {s : State U Ω P} {i : Nat} {u : U} {τ : Tape P}
    (history : Public.Covered s.project roots) (seen : i ∈ (D.sample s).seen)
    (up : (D.sample s).ops i = .update u τ) :
    roots ⟨u, i, (D.sample s).net.materialize ((D.sample s).net.dag.past i)⟩ := by
  have msg : (D.sample s).net.isUpdate i = true := by
    rw [Network.isUpdate, ((D.sample s).honest i seen).2, up]
    rfl
  rcases s with ⟨seed, _ | g⟩
  · exact False.elim (Finset.notMem_empty _ seen)
  · have ht := history g.project rfl i seen msg
    change roots ⟨(g.whole.ops i).author, i,
      g.whole.net.materialize (g.whole.net.dag.past i)⟩ at ht
    change g.whole.ops i = .update u τ at up
    rw [up] at ht
    exact ht

variable {A : Game.Player U (Controller.Reply n (Reply U P))}

theorem multi_covered (many : (D.publicInputs ω.1).Multi k A roots) :
    Public.Covered (D.controller.source.game.finalState A k w ω).1.1.project roots :=
  D.finish_covered k ω w 0 (D.controller.source.game.init k ω).1
    (A (D.controller.source.game.init k ω).2)
    (D.empty_sourced ω.1) rfl (Public.covered_none _) many

theorem multi_update (many : (D.publicInputs ω.1).Multi k A roots)
    {i : Nat} {v : U} {τ : Tape P}
    (seen : i ∈ (D.controller.final A k w ω).seen)
    (up : (D.controller.final A k w ω).ops i = .update v τ) :
    let y := D.controller.final A k w ω
    roots ⟨v, i, y.net.materialize (y.net.dag.past i)⟩ ∧ τ = D.tape ω.1 v i :=
  ⟨D.covered_update (D.multi_covered k ω w many) seen up, D.final_tape k ω w A seen up⟩

theorem multi_calls (many : (D.publicInputs ω.1).Multi k A roots)
    {e : Trial P} (he : e ∈ (D.controller.final A k w ω).calls) :
    ∃ p, roots p ∧ e ∈ (p.tree.plan (D.keys ω.1) p.author (D.tape ω.1 p.author p.op)).checks := by
  let y := D.controller.final A k w ω
  obtain ⟨i, mem, call⟩ := List.mem_flatMap.mp he
  have hi : i ∈ y.seen := (Finset.mem_sort _).mp mem
  change e ∈ (y.ops i).checks y.keys (y.net.materialize (y.net.dag.past i)) at call
  cases eq : y.ops i with
  | update v τ =>
    obtain ⟨covered, tape⟩ := D.multi_update k ω w many hi eq
    have keys : y.keys = D.keys ω.1 := (D.final_sourced k ω w A).1
    rw [eq, tape, keys] at call
    exact ⟨_, covered, call⟩
  | _ => simp [eq, Action.checks] at call

theorem multi_correct (many : (D.publicInputs ω.1).Multi k A roots)
    (ok : ∀ p, roots p → (p.tree.plan (D.keys ω.1) p.author (D.tape ω.1 p.author p.op)).Ok) :
    (D.controller.final A k w ω).Correct ∧
      (D.controller.source.game.run A k w ω).autoWin = false := by
  apply D.final_correct
  intro e he
  obtain ⟨p, valid, included⟩ := D.multi_calls k ω w many he
  exact ok p valid e included

end Proofs.BeeKEM.Security.Live.Data

module

public import Proofs.BeeKEM.Security.LiveSingleMatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

open SingleChallenge IdealSecret

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
  (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  {p : Public.Root U P}

theorem call_state (st : Controller.State U (State U Ω P) × Nat)
    (r : Request U) (v : Option Bool) (src : D.Sourced st.1.1) (seed : st.1.1.seed = ω.1) :
    ((D.publicInputs ω.1).plain k (project st.1) r).state =
      project (D.controller.source.game.call k ω st r v).state.1 := by
  have eq := D.plain_state st.1 k r src
  rw [seed] at eq
  rw [eq]
  cases r <;> rcases v with _ | (_ | _) <;> rfl

theorem finish_scoped (j : Nat) (st : Controller.State U (State U Ω P) × Nat)
    (a : Strategy U (Controller.Reply n (Reply U P)))
    (src : D.Sourced st.1.1) (seed : st.1.1.seed = ω.1)
    (history : Public.Scoped st.1.1.project p)
    (limit : (D.publicInputs ω.1).Follows k p (project st.1) a) :
    Public.Scoped (D.controller.source.game.finish k ω w j st a).1.1.project p := by
  induction a generalizing st j with
  | stop => exact history
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    have progress := D.call_progress k ω st r v
    have current := (D.publicInputs ω.1).plain_scoped k (s := project st.1) history limit.1
    have tail := limit.2 ans.reply
    rw [D.call_state k ω st r v src seed] at current tail
    exact ih ans.reply (j + r.cost) ans.state (progress.sourced src)
      (progress.seed.trans seed) current tail

theorem scoped_update {s : State U Ω P} {i : Nat} {u : U} {τ : Tape P}
    (history : Public.Scoped s.project p) (seen : i ∈ (D.sample s).seen)
    (up : (D.sample s).ops i = .update u τ) :
    Public.Root.mk u i ((D.sample s).net.materialize ((D.sample s).net.dag.past i)) = p := by
  have msg : (D.sample s).net.isUpdate i = true := by
    rw [Network.isUpdate, ((D.sample s).honest i seen).2, up]
    rfl
  rcases s with ⟨seed, _ | g⟩
  · exact False.elim (Finset.notMem_empty _ seen)
  · have eq := history g.project rfl i seen msg
    change Public.Root.mk (g.whole.ops i).author i
      (g.whole.net.materialize (g.whole.net.dag.past i)) = p at eq
    change g.whole.ops i = .update u τ at up
    rw [up] at eq
    exact eq

variable {A : Game.Player U (Controller.Reply n (Reply U P))}
  {u : U} {m : Nat} {tree : Tree U P}

theorem single_scoped (one : (D.publicInputs ω.1).Single k A u m tree) :
    Public.Scoped (D.controller.source.game.finalState A k w ω).1.1.project ⟨u, m, tree⟩ :=
  D.finish_scoped k ω w 0 (D.controller.source.game.init k ω).1
    (A (D.controller.source.game.init k ω).2)
    (D.empty_sourced ω.1) rfl (Public.scoped_none _) one

theorem single_update (one : (D.publicInputs ω.1).Single k A u m tree)
    {i : Nat} {v : U} {τ : Tape P}
    (seen : i ∈ (D.controller.final A k w ω).seen)
    (up : (D.controller.final A k w ω).ops i = .update v τ) :
    let y := D.controller.final A k w ω
    v = u ∧ i = m ∧ y.net.materialize (y.net.dag.past i) = tree ∧ τ = D.tape ω.1 u m := by
  obtain ⟨author, pos, tr⟩ := Public.Root.mk.inj
    (D.scoped_update (D.single_scoped k ω w one) seen up)
  exact ⟨author, pos, tr, by rw [D.final_tape k ω w A seen up, author, pos]⟩

theorem single_calls (one : (D.publicInputs ω.1).Single k A u m tree)
    {e : Trial P} (he : e ∈ (D.controller.final A k w ω).calls) :
    e ∈ (tree.plan (D.keys ω.1) u (D.tape ω.1 u m)).checks := by
  let y := D.controller.final A k w ω
  obtain ⟨i, mem, call⟩ := List.mem_flatMap.mp he
  have hi : i ∈ y.seen := (Finset.mem_sort _).mp mem
  change e ∈ (y.ops i).checks y.keys (y.net.materialize (y.net.dag.past i)) at call
  cases eq : y.ops i with
  | update v τ =>
    obtain ⟨author, _, tr, tape⟩ := D.single_update k ω w one hi eq
    have keys : y.keys = D.keys ω.1 := (D.final_sourced k ω w A).1
    rw [eq, author, tape, keys, tr] at call
    exact call
  | _ => simp [eq, Action.checks] at call

theorem single_correct (one : (D.publicInputs ω.1).Single k A u m tree)
    (ok : (tree.plan (D.keys ω.1) u (D.tape ω.1 u m)).Ok) :
    (D.controller.final A k w ω).Correct ∧
      (D.controller.source.game.run A k w ω).autoWin = false :=
  D.final_correct k ω w A fun e he ↦ ok e (D.single_calls k ω w one he)

end Proofs.BeeKEM.Security.Live.Data

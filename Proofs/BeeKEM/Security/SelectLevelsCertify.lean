module

public import Proofs.BeeKEM.Security.SelectLevelsFour

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Gate

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {U Ω : Type} [DecidableEq U]
    (test : Nat → Nat → P.PK → Bool) (D : Data U Ω P n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem issued_pass (st : Archive.Machine U Ω P) (u : U) :
    let ans := D.controller.source.game.call k ω st (.update u) none
    ∀ i ∈ (D.sample ans.state.1.1).seen, ∀ v path ds, (D.sample ans.state.1.1).net.msg i = .update v path ds →
      Request.record ans (.update u) = .update v i →
      pass test (.update u) ans.reply = true → Pass test i path := by
  rcases st with ⟨⟨⟨seed, _ | g⟩, used⟩, j⟩
  · intro _ i mem
    exact (Finset.notMem_empty _ mem).elim
  · let ans := (D.transition k ⟨seed,some g⟩ (.update u)).answer
    change ∀ i ∈ (D.sample ans.state).seen, ∀ v path ds, (D.sample ans.state).net.msg i = .update v path ds →
      Query.update u ans.op = .update v i →
      pass (n := n) test (.update u) (.inl ans.reply) = true → Pass test i path
    unfold ans
    erw [Data.transition,Data.issue]
    split
    · intro i mem v path ds eq new ok
      obtain ⟨rfl,rfl⟩ := Query.update.inj new
      let op := Action.update u (D.tape seed u g.rank)
      change (g.network op).msg g.rank = .update u path ds at eq
      simp only [pass,Group.entry,Group.publish,Group.published] at ok
      unfold op at eq
      rw [eq] at ok
      exact (inspect_iff test _ _).mp ok
    · intro i mem v path ds eq new _
      obtain ⟨rfl,rfl⟩ := Query.update.inj new
      exact ((g.positive _ mem).ne' rfl).elim

theorem preserve (st : Archive.Machine U Ω P) (r : Request U) (bit : Option Bool) :
    let ans := D.controller.source.game.call k ω st r bit
    Passed test (D.sample st.1.1) → pass test r ans.reply = true →
      Passed test (D.sample ans.state.1.1) := by
  intro ans good ok i seen v path ds eq
  rcases D.publishes.call k ω st r bit i seen with ⟨mem,same⟩|fresh
  · exact good i mem v path ds (same.trans eq)
  change Published i (r.record ans) ((D.sample ans.state.1.1).net.msg i) at fresh
  rw [eq,Published] at fresh
  cases r with
  | update u => rcases bit with _|(_|_) <;> exact issued_pass test D k ω st u i seen v path ds eq fresh ok
  | _ => contradiction

theorem passed_finish (j : Nat) (st : Archive.Machine U Ω P) (a : Strategy U (Archive.Response U P n))
    (start : Passed test (D.sample st.1.1))
    (endTrue : (D.controller.source.game.execute k ω w j st (guard test a)).guess = true) :
    Passed test (D.sample (D.controller.source.game.finish k ω w j st a).1.1) := by
  induction a generalizing st j with
  | stop => exact start
  | ask r next ih =>
    let bit := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r bit
    rw [guard,Game.execute,Transcript.record] at endTrue
    dsimp only at endTrue
    by_cases ok : pass test r ans.reply = true
    · rw [ite_eq_left ok] at endTrue
      exact ih ans.reply _ _ (preserve test D k ω st r bit start ok) endTrue
    rw [ite_eq_right ok] at endTrue
    contradiction

theorem passed_of_true (f : Transform Ω n) (A : Game.Player U (Archive.Response U P n))
    (hit : ((D.derived f).game.run (player test A) k w ω).guess = true) :
    Passed test (D.derivedFinal f A k w ω) := by
  rw [D.adapt_run, adapt] at hit
  rw [D.adapt_final]
  exact passed_finish test D k ω w 0 (D.controller.source.game.init k ω).1
    (D.adapt f k ω.1 w A (D.controller.source.game.init k ω).2)
    (fun _ mem ↦ (Finset.notMem_empty _ mem).elim) hit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Gate

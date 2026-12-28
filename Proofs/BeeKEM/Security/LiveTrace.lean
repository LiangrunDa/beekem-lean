module

public import Proofs.BeeKEM.Security.LiveNumbered

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
variable (D : Data U Ω P n)
variable (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
variable (j : Nat) (st : Controller.State U (State U Ω P) × Nat)
variable (a : Strategy U (Controller.Reply n (Reply U P)))

theorem call_check (r : Request U) (v : Option Bool) :
    let ans := D.controller.source.game.call k ω st r v
    Checks (D.sample ans.state.1.1) → ans.autoWin = false := by
  cases r with
  | challenge u c => rcases v with _ | (_ | _) <;> exact fun _ ↦ rfl
  | reveal u c => rcases v with _ | (_ | _) <;> exact fun _ ↦ rfl
  | compromise u =>
    rcases v with _ | (_ | _) <;> exact (D.transition k st.1.1 (.compromise u)).check
  | _ => rcases v with _ | (_ | _) <;> exact (D.transition k st.1.1 _).check

theorem finish_progress :
    D.Progress st.1.1 (D.controller.source.game.finish k ω w j st a).1.1 := by
  induction a generalizing st j with
  | stop => exact Progress.refl _ _
  | ask r next ih =>
    dsimp only [Game.finish]
    exact (D.call_progress k ω st r _).trans (ih _ _ _)

theorem execute_check
    (ok : Checks (D.sample (D.controller.source.game.finish k ω w j st a).1.1)) :
    (D.controller.source.game.execute k ω w j st a).autoWin = false := by
  induction a generalizing st j with
  | stop => rfl
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    have later := D.finish_progress k ω w (j + r.cost) ans.state (next ans.reply)
    have now := D.call_check k ω st r v (later.extendsSample.back ok)
    have tail := ih ans.reply (j + r.cost) ans.state ok
    exact Bool.or_eq_false_iff.mpr ⟨now, tail⟩

variable (A : Game.Player U (Controller.Reply n (Reply U P)))

theorem final_progress :
    D.Progress ⟨ω.1, none⟩ (D.controller.source.game.finalState A k w ω).1.1 :=
  D.finish_progress k ω w 0 (D.controller.source.game.init k ω).1
    (A (D.controller.source.game.init k ω).2)

theorem final_sourced :
    let y := D.controller.final A k w ω
    y.keys = D.keys ω.1 ∧ y.net.initial = D.initial ω.1 y.net.creator ∧
      ∀ i ∈ y.seen, D.supplied ω.1 i (y.ops i) := by
  have progress := D.final_progress k ω w A
  have src := progress.sourced (D.empty_sourced ω.1)
  exact ⟨src.keys.trans (congrArg D.keys progress.seed),
    src.initial.trans (congrArg (fun z ↦ D.initial z _) progress.seed),
    fun i hi ↦ by
      have hs := src.action i hi
      rw [progress.seed] at hs
      exact hs⟩

theorem final_tape {u : U} {i : Nat} {τ : Tape P}
    (hi : i ∈ (D.controller.final A k w ω).seen)
    (up : (D.controller.final A k w ω).ops i = .update u τ) :
    τ = D.tape ω.1 u i := by
  have h := (D.final_sourced k ω w A).2.2 i hi
  rw [up] at h
  exact h

theorem final_correct (ok : ∀ e ∈ (D.controller.final A k w ω).calls, e.ok) :
    (D.controller.final A k w ω).Correct ∧
      (D.controller.source.game.run A k w ω).autoWin = false :=
  ⟨(Checks.of_calls ok).correct,
    D.execute_check k ω w 0 (D.controller.source.game.init k ω).1
      (A (D.controller.source.game.init k ω).2) (Checks.of_calls ok)⟩

theorem locate
    (bad : ¬ (D.controller.final A k w ω).Correct ∨
      (D.controller.source.game.run A k w ω).autoWin = true) :
    let y := D.controller.final A k w ω
    ∃ j < y.calls.length, y.ErrorAt j := by
  by_contra absent
  have ok : ∀ e ∈ (D.controller.final A k w ω).calls, e.ok := by
    intro e he
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp he
    by_contra h
    exact absent ⟨i, hi, e, (List.getElem?_eq_getElem hi).trans (congrArg some eq), h⟩
  obtain ⟨good, clean⟩ := D.final_correct k ω w A ok
  exact bad.elim (fun h ↦ h good) (fun h ↦ Bool.false_ne_true (clean.symm.trans h))

theorem wins_iff (b : Bool) (ok : ∀ e ∈ (D.controller.final A k w ω).calls, e.ok) :
    let t := D.controller.source.game.run A k w ω
    Game.Wins k b t ↔ Game.Accept k b t := by
  simp [Game.Wins, Game.Accept, (D.final_correct k ω w A ok).2]

end Proofs.BeeKEM.Security.Live.Data

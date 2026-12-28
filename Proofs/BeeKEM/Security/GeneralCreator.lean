module

public import Proofs.BeeKEM.Security.GeneralSelectLatestLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}

def State.creator (s : State U Ω P) : Option U := s.group.map fun g ↦ g.whole.net.creator

namespace Data

variable (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n))
  (w : Nat → Bool) (j : Nat) (st : Controller.State U (State U Ω P) × Nat)

theorem issue_creator (r : Request U) (seed : Ω) (g : Group U P) (a : Action U P)
    (src : D.supplied seed g.rank a)
    (made : ∀ b : Answer (State U Ω P) (Reply U P), b.op = g.rank →
      Published g.rank (r.record b) (a.send g.whole.keys (g.tree a.author))) :
    (D.issue r seed g a src made).answer.state.creator = some g.whole.net.creator := by
  unfold issue
  split <;> rfl

theorem deliver_creator (seed : Ω) (g : Group U P) (u : U) (c : Nat) (x : U) :
    (D.deliver seed g k u c x).answer.state.creator = some g.whole.net.creator := by
  unfold deliver
  split
  · rfl
  · split <;> rfl

theorem transition_creator (s : State U Ω P) (r : Request U) (b : U)
    (eq : (D.transition k s r).answer.state.creator = some b) :
    s.creator = some b ∨ r.record (D.transition k s r).answer = .create b 0 := by
  rcases s with ⟨seed, _ | g⟩
  · cases r with
    | create u xs =>
      cases xs with
      | nil => exact .inr (by obtain rfl := Option.some.inj eq; rfl)
      | cons => contradiction
    | _ => contradiction
  · left
    cases r with
    | add | remove | update =>
      erw [transition, issue_creator] at eq
      exact eq
    | deliver =>
      rw [transition, deliver_creator] at eq
      exact eq
    | create u xs => cases xs <;> exact eq
    | _ => exact eq

theorem call_creator (r : Request U) (v : Option Bool) (b : U)
    (eq : (D.controller.source.game.call k ω st r v).state.1.1.creator = some b) :
    st.1.1.creator = some b ∨ r.record (D.controller.source.game.call k ω st r v) =
      .create b 0 := by
  cases r with
  | challenge | reveal | compromise => rcases v with _ | (_ | _) <;> exact .inl eq
  | _ => rcases v with _ | (_ | _) <;> exact D.transition_creator k st.1.1 _ b eq

theorem execute_creator (a : Strategy U (Controller.Reply n (Reply U P))) (b : U)
    (eq : (D.controller.source.game.finish k ω w j st a).1.1.creator = some b) :
    st.1.1.creator = some b ∨
      Query.create b 0 ∈ (D.controller.source.game.execute k ω w j st a).log := by
  induction a generalizing j st with
  | stop => exact .inl eq
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    rcases ih ans.reply (j + r.cost) ans.state eq with opened | later
    · rcases D.call_creator k ω st r v b opened with prev | now
      · exact .inl prev
      · exact .inr (List.mem_cons.mpr (.inl now.symm))
    · exact .inr (List.mem_cons_of_mem _ later)

variable (B : Game.Player U (Controller.Reply n (Reply U P)))

theorem creator_recorded (present : (D.controller.final B k w ω).seen.Nonempty) :
    Query.create (D.controller.final B k w ω).net.creator 0 ∈
      (D.controller.source.game.run B k w ω).log := by
  have eq : (D.controller.source.game.finalState B k w ω).1.1.creator =
      some (D.controller.final B k w ω).net.creator := by
    change (D.sample (D.controller.source.game.finalState B k w ω).1.1).seen.Nonempty at present
    change _ = some (D.sample (D.controller.source.game.finalState B k w ω).1.1).net.creator
    generalize (D.controller.source.game.finalState B k w ω).1.1 = s at *
    rcases s with ⟨seed, _ | g⟩
    · exact (Finset.not_nonempty_empty present).elim
    · rfl
  exact (D.execute_creator k ω w 0 (D.controller.source.game.init k ω).1
    (B (D.controller.source.game.init k ω).2) _ eq).resolve_left (by simp [State.creator,
      Controller.source, controller, Source.game])

theorem derived_creator (f : Transform Ω n) (present : (D.derivedFinal f B k w ω).seen.Nonempty) :
    Query.create (D.derivedFinal f B k w ω).net.creator 0 ∈ ((D.derived f).game.run B k w ω).log := by
  rw [Data.adapt_final] at present ⊢
  rw [Data.adapt_run]
  exact D.creator_recorded k ω w _ present

end Data
end Proofs.BeeKEM.Security.Live

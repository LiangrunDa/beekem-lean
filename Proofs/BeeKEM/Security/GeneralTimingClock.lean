module

public import Proofs.BeeKEM.Security.GeneralCutReceipt
public import Proofs.BeeKEM.Security.LiveDerivedAdapt

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open SingleChallenge IdealSecret Archive

variable {U Ω : Type} {P : Suite} {n : Nat}

namespace Wide.Select.Timing

structure Moment (g : DAG) (front : List (Query U)) (x : U) (s : View)
    (back : List (Query U)) (cut : Nat) : Prop where
  inside : ∀ i ∈ s, i < cut
  requested : ∀ u ctr i, Query.challenge u ctr i ∈ front → 0 < i → i < cut
  earlier : ∀ u i, Query.update u i ∈ front → 0 < i → i < cut
  owned : ∀ i, Query.update x i ∈ front → 0 < i → i ∈ s
  previous : ∀ v, Query.compromise x v ∈ front → v ⊆ s
  later : ∀ u i, Query.update u i ∈ back → 0 < i → cut ≤ i ∧ (u = x → s ⊆ g.past i)

def Timeline (g : DAG) (qs : List (Query U)) : Prop :=
  ∀ front x s back, qs = front ++ Query.compromise x s :: back →
    ∃ cut, Moment g front x s back cut

end Wide.Select.Timing

open Wide.Select.Timing

namespace Data

variable [DecidableEq U] (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n))
  (w : Nat → Bool) (j : Nat) (st : Machine U Ω P) {r : Request U} {u : U} {i : Nat}

theorem publication
    (up : Query.update u i = r.record (answerAt D k ω w j st r)) (pos : 0 < i) :
    let t := (answerAt D k ω w j st r).state.1.1
    st.1.1.rank = i ∧ i ∈ (D.sample t).seen ∧ (D.sample t).net.dag.past i = st.1.1.inbox u ∧
      i ∈ t.inbox u := by
  cases r with
  | update a =>
    obtain ⟨rfl, rfl⟩ := Query.update.inj up
    rcases st with ⟨⟨⟨seed, _ | group⟩, seen⟩, idx⟩
    · exact (Nat.not_lt_zero 0 pos).elim
    let ans := (D.transition k ⟨seed, some group⟩ (.update u)).answer
    change 0 < ans.op at pos
    change group.rank = ans.op ∧ ans.op ∈ (D.sample ans.state).seen ∧
      (D.sample ans.state).net.dag.past ans.op = group.inbox u ∧ ans.op ∈ ans.state.inbox u
    unfold ans at pos ⊢
    erw [transition, issue] at pos ⊢
    split at pos
    · rename_i legal
      rw [dite_eq_left legal]
      let act := Action.update u (D.tape seed u group.rank)
      refine ⟨rfl, Finset.mem_insert_self .., group.past_new act, ?_⟩
      change group.rank ∈ group.advance act u
      simp [Group.advance, act, Action.author]
    · exact (Nat.not_lt_zero 0 pos).elim
  | _ => contradiction

theorem later_updates (a : Strategy U (Response U P n))
    (up : Query.update u i ∈ (D.controller.source.game.execute k ω w j st a).log)
    (pos : 0 < i) :
    st.1.1.rank ≤ i ∧ st.1.1.inbox u ⊆
      (D.sample (D.controller.source.game.finish k ω w j st a).1.1).net.dag.past i := by
  induction a generalizing st j with
  | stop => contradiction
  | ask call next ih =>
    let ans := answerAt D k ω w j st call
    rcases List.mem_cons.mp up with now | more
    · obtain ⟨eq, mem, past, _⟩ := D.publication k ω w j st now pos
      have endStep := D.finish_progress k ω w (j+call.cost) ans.state (next ans.reply)
      exact ⟨eq.le, (show (D.sample _).net.dag.past i = st.1.1.inbox u from
        (endStep.extendsSample.past i mem).trans past).symm.subset⟩
    · have step := D.call_progress k ω st call (if call.cost = 0 then none else some (w j))
      obtain ⟨le, sub⟩ := ih ans.reply (j+call.cost) ans.state more
      exact ⟨step.grows.trans le, (step.inbox u).trans sub⟩

theorem moment_from (a : Strategy U (Response U P n)) {front back : List (Query U)}
    {x : U} {s : View}
    (split : (D.controller.source.game.execute k ω w j st a).log =
      front ++ Query.compromise x s :: back) :
    let g := (D.sample (D.controller.source.game.finish k ω w j st a).1.1).net.dag
    ∃ cut, st.1.1.rank ≤ cut ∧ st.1.1.inbox x ⊆ s ∧ Moment g front x s back cut := by
  induction a generalizing st j front with
  | stop => simp [Game.execute] at split
  | ask call next ih =>
    let ans := answerAt D k ω w j st call
    have progress := D.call_progress k ω st call (if call.cost = 0 then none else some (w j))
    change call.record ans :: (D.controller.source.game.execute k ω w (j+call.cost) ans.state
      (next ans.reply)).log = _ at split
    cases front with
    | nil =>
      obtain ⟨now, rest⟩ := List.cons.inj split
      obtain ⟨rfl, rfl⟩ := compromise_result D k ω w j st now.symm
      subst back
      refine ⟨st.1.1.rank, le_rfl, Finset.Subset.refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun i mem ↦ (D.present _ _ ((Archive.inbox D st.1.1 x).1 mem)).2
      · exact fun _ _ _ mem ↦ by contradiction
      · exact fun _ _ mem ↦ by contradiction
      · exact fun _ mem ↦ by contradiction
      · exact fun _ mem ↦ by contradiction
      · intro b l up pos
        obtain ⟨le, sub⟩ := D.later_updates k ω w (j+0) ans.state (next ans.reply) up pos
        exact ⟨progress.grows.trans le, by rintro rfl; exact (progress.inbox b).trans sub⟩
    | cons hd rest =>
      obtain ⟨rfl, tail⟩ := List.cons.inj split
      obtain ⟨cut, le, sub, old⟩ := ih ans.reply (j+call.cost) ans.state tail
      refine ⟨cut, progress.grows.trans le, (progress.inbox x).trans sub, old.inside,
        ?_, ?_, ?_, ?_, old.later⟩
      · intro b ctr l h pos
        rcases List.mem_cons.mp h with now | later
        · obtain ⟨_, idx⟩ := challenge_result D k ω w j st now pos
          exact (D.present _ _ (D.resolves _ idx).1).2.trans_le (progress.grows.trans le)
        · exact old.requested b ctr l later pos
      · intro b l up pos
        rcases List.mem_cons.mp up with now | later
        · have mem := (D.publication k ω w j st now pos).2.1
          exact (D.present _ _ mem).2.trans_le le
        · exact old.earlier b l later pos
      · intro l up pos
        rcases List.mem_cons.mp up with now | later
        · exact sub (D.publication k ω w j st now pos).2.2.2
        · exact old.owned l later pos
      · intro v leak
        rcases List.mem_cons.mp leak with now | later
        · have eq := (compromise_result D k ω w j st now).2
          exact eq.subset.trans ((progress.inbox x).trans sub)
        · exact old.previous v later

theorem timeline (A : Game.Player U (Response U P n)) :
    let t := D.controller.source.game.run A k w ω
    Timeline t.dag t.log := by
  intro t front x s back split
  obtain ⟨cut, _, _, ok⟩ := D.moment_from k ω w 0 (D.controller.source.game.init k ω).1
    (A (D.controller.source.game.init k ω).2) split
  exact ⟨cut, D.controller.final_graph A k w ω ▸ ok⟩

theorem timeline_derived (f : Transform Ω n) (A : Game.Player U (Response U P n)) :
    let t := (D.derived f).game.run A k w ω
    Timeline t.dag t.log := by
  rw [D.adapt_run]
  exact D.timeline k ω w _

end Data

end Proofs.BeeKEM.Security.Live

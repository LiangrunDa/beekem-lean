module

public import Proofs.BeeKEM.Security.PrefixLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Controller

open IdealSecret SingleChallenge

variable {U Ω S R : Type} [DecidableEq U] {P : Suite} {n : Nat}
  {D : Controller U Ω S R P n} {k i j : Nat} {w : Nat → Bool}
  {ω : Coins Ω (Bits n)} {A : Game.Player U (Reply n R)}
  {s : State U S} {a : Strategy U (Reply n R)}

theorem Publishes.prior_update_by_from (pub : D.Publishes) (lo : j ≤ i)
    (hit : D.activeFrom k ω w i j s a = true) :
    let t := D.source.game.execute k ω w j (s, j) a
    let x := D.sample s.1
    ∃ u c e, target (i-j) t = some (.challenge u c e) ∧
      ((e ∈ x.seen ∧ ∃ patch ds, x.net.msg e = .update u patch ds) ∨
        Query.update u e ∈ history (i-j) t.log) := by
  induction a generalizing j s with
  | stop => contradiction
  | ask r next ih =>
    let bit := if r.cost = 0 then none else some (w j)
    let ans := D.source.game.call k ω (s, j) r bit
    rw [activeFrom] at hit
    dsimp only [Game.execute]
    by_cases later : j + r.cost ≤ i
    · rw [ite_eq_left later] at hit
      have step := ih ans.reply (s := ans.state.1) later hit
      have adv : ans.state.2 = j + r.cost := D.source.advance _ _ _ _ _
      have eta : (ans.state.1, j + r.cost) = ans.state := by rw [← adv]
      rw [eta] at step
      rw [target_later _ _ _ later, Transcript.record]
      dsimp only
      rw [history_cons_later _ _ _ later]
      obtain ⟨u, c, e, present, origin⟩ := step
      refine ⟨u, c, e, present, ?_⟩
      rcases origin with ⟨mem, patch, ds, msg⟩ | logged
      · rcases pub.call k ω (s, j) r bit e mem with ⟨old, same⟩ | issued
        · exact .inl ⟨old, patch, ds, same.trans msg⟩
        · change Published e (r.record ans) ((D.sample ans.state.1.1).net.msg e) at issued
          rw [msg, Published] at issued
          exact .inr (List.mem_cons.mpr (.inl issued.symm))
      · exact .inr (List.mem_cons_of_mem _ logged)
    · rw [ite_eq_right later] at hit
      have one : r.cost ≤ 1 := by cases r <;> simp [Request.cost]
      have isCh : r.cost ≠ 0 := by omega
      rw [show i - j = 0 by omega, target_now _ _ _ isCh]
      obtain ⟨u, c, e, patch, ds, now, mem, msg⟩ := answers_update hit k ω j (w j)
      exact ⟨u, c, e, congrArg some now, .inl ⟨mem, patch, ds, msg⟩⟩

theorem Publishes.prior_update_from (pub : D.Publishes) (lo : j ≤ i)
    (hit : D.activeFrom k ω w i j s a = true) :
    let t := D.source.game.execute k ω w j (s, j) a
    let x := D.sample s.1
    ∃ u c e, target (i-j) t = some (.challenge u c e) ∧
      ((e ∈ x.seen ∧ x.net.isUpdate e = true) ∨ IsUpdate (history (i-j) t.log) e) := by
  obtain ⟨u, c, e, present, origin⟩ := pub.prior_update_by_from lo hit
  refine ⟨u, c, e, present, ?_⟩
  rcases origin with ⟨mem, _, _, msg⟩ | logged
  · exact .inl ⟨mem, by rw [Network.isUpdate, msg]⟩
  · exact .inr ⟨u, logged⟩

theorem Publishes.prior_update_by (pub : D.Publishes) (hit : D.active A k w i ω = true) :
    let t := D.source.game.run A k w ω
    ∃ u c e, target i t = some (.challenge u c e) ∧ Query.update u e ∈ history i t.log := by
  let start := D.source.game.init k ω
  have prior := pub.prior_update_by_from (s := start.1.1) (a := A start.2) (Nat.zero_le i) hit
  rw [Nat.sub_zero] at prior
  obtain ⟨u, c, e, present, origin⟩ := prior
  refine ⟨u, c, e, present, origin.resolve_left ?_⟩
  rintro ⟨mem, _⟩
  change e ∈ (D.sample (D.init k ω.1).1).seen at mem
  simp [pub.empty] at mem

theorem Publishes.prior_update (pub : D.Publishes) (hit : D.active A k w i ω = true) :
    let t := D.source.game.run A k w ω
    ∃ u c e, target i t = some (.challenge u c e) ∧ IsUpdate (history i t.log) e := by
  obtain ⟨u, c, e, present, logged⟩ := pub.prior_update_by hit
  exact ⟨u, c, e, present, u, logged⟩

end Proofs.BeeKEM.Security.Controller

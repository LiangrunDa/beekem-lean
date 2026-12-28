module

public import Proofs.BeeKEM.Security.LiveSeriesOpen

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

open SingleChallenge IdealSecret

variable {P : Suite} {n : Nat} {Ω : Type}
  (D : Data Bool Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem finish_active_open (s : LiveState Ω P) (j : Nat)
    (a : Strategy Bool (Pair.Response P n)) (ok : AdmissibleOpen a)
    (reach : D.Progress ⟨ω.1, none⟩ s.1.1)
    (start : Active (D.initial ω.1) (personal D ω.1) s.1.1.project) :
    Active (D.initial ω.1) (personal D ω.1)
      (D.controller.source.game.finish k ω w j s a).1.1.project := by
  induction a generalizing s j with
  | stop => exact start
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω s r v
    have now := Active.step_open (s := project s.1) (generated D ω.1) k start ok.1
    rw [projected D k ω reach r v] at now
    exact ih ans.reply ans.state (j + r.cost) (ok.2 ans.reply)
      (reach.trans (D.call_progress k ω s r v)) now

def afterInvite : LiveState Ω P :=
  let G := D.controller.source.game
  let start := G.init k ω
  let a := G.call k ω start.1 (.create false []) none
  let b := G.call k ω a.state (.add false true) none
  let c := G.call k ω b.state (.deliver false 2 true) none
  c.state

theorem afterInvite_ready :
    D.Progress ⟨ω.1, none⟩ (afterInvite D k ω).1.1 ∧
      Active (D.initial ω.1) (personal D ω.1) (afterInvite D k ω).1.1.project := by
  let G := D.controller.source.game
  let start := G.init k ω
  let a := G.call k ω start.1 (.create false []) none
  let b := G.call k ω a.state (.add false true) none
  let c := G.call k ω b.state (.deliver false 2 true) none
  have reach : D.Progress ⟨ω.1, none⟩ start.1.1.1 := Data.Progress.refl _ _
  have ha : D.Progress ⟨ω.1, none⟩ a.state.1.1 :=
    reach.trans (D.call_progress k ω start.1 (.create false []) none)
  have hb : D.Progress ⟨ω.1, none⟩ b.state.1.1 :=
    ha.trans (D.call_progress k ω a.state (.add false true) none)
  have hc : D.Progress ⟨ω.1, none⟩ c.state.1.1 :=
    hb.trans (D.call_progress k ω b.state (.deliver false 2 true) none)
  let I := D.publicInputs ω.1
  have sa : project a.state.1 = (some (Pair.start I), ∅) := by
    exact (projected D k ω (s := start.1) reach (.create false []) none).symm.trans
      (congrArg Answer.state (Pair.create_step I k))
  have sb : project b.state.1 = (some (Pair.invite I), ∅) := by
    have eq := (projected D k ω (s := a.state) ha (.add false true) none).symm
    rw [sa] at eq
    exact eq.trans (congrArg Answer.state (Pair.add_step I k))
  have sc : project c.state.1 = (some (Pair.joined I), ∅) := by
    have eq := (projected D k ω (s := b.state) hb (.deliver false 2 true) none).symm
    rw [sb] at eq
    exact eq.trans (congrArg Answer.state (Pair.deliver_step I k))
  have started : Active (D.initial ω.1) (personal D ω.1) c.state.1.1.project :=
    ⟨Pair.joined I, congrArg Prod.fst sc, joined I _⟩
  exact ⟨hc, started⟩

variable {tail : Fork.Tail P n}

theorem final_active_open (ok : PolicyOpen tail) :
    Active (D.initial ω.1) (personal D ω.1)
      (D.controller.source.game.finalState (player tail) k w ω).1.1.project := by
  let G := D.controller.source.game
  let start := G.init k ω
  let a := G.call k ω start.1 (.create false []) none
  let b := G.call k ω a.state (.add false true) none
  let c := G.call k ω b.state (.deliver false 2 true) none
  obtain ⟨hc, started⟩ := afterInvite_ready D k ω
  exact finish_active_open D k ω w c.state 0
    (tail [start.2, a.reply, b.reply, c.reply]) (ok _) hc started

theorem final_ledger_open (ok : PolicyOpen tail) :
    let y := D.controller.final (player tail) k w ω
    Ledger (D.initial ω.1) (personal D ω.1) y.net y.seen := by
  let s := (D.controller.source.game.finalState (player tail) k w ω).1.1
  have h : Active (D.initial ω.1) (personal D ω.1) s.project := final_active_open D k ω w ok
  change Ledger _ _ (D.sample s).net (D.sample s).seen
  obtain ⟨g, hg, current⟩ := h
  clear_value s
  rcases s with ⟨_, _ | b⟩
  · contradiction
  · obtain rfl : b.project = g := Option.some.inj hg
    exact current.ledger

theorem leaf_origin_open (ok : PolicyOpen tail) {v : View} {u : Bool} {q : P.PK}
    (sub : v ⊆ (D.controller.final (player tail) k w ω).seen) (first : 1 ∈ v)
    (key : ((D.controller.final (player tail) k w ω).net.materialize v).key u = some q) :
    let y := D.controller.final (player tail) k w ω
    q = D.initial ω.1 u ∨ ∃ j ∈ v, 2 ≤ j ∧
      y.ops j = .update u (D.tape ω.1 u j) ∧ q = personal D ω.1 u j := by
  let y := D.controller.final (player tail) k w ω
  have h := ((final_ledger_open D k ω w ok).restrict sub first).materialize.labels u q key
  rcases h with initial | ⟨j, hj, le, rot, fresh⟩
  · exact .inl initial
  · refine .inr ⟨j, hj, le, ?_, fresh⟩
    have seen : j ∈ y.seen := sub hj
    change (y.net.msg j).Rotates u at rot
    rw [(y.honest j seen).2] at rot
    change y.ops j = _
    cases up : y.ops j with
    | update x τ =>
      rw [up] at rot
      have same : u = x := rot
      subst x
      rw [D.final_tape k ω w (player tail) seen up]
    | _ => rw [up] at rot; contradiction

theorem update_source_open (ok : PolicyOpen tail) {i : Nat} {u : Bool} {τ : Tape P}
    (seen : i ∈ (D.controller.final (player tail) k w ω).seen)
    (up : (D.controller.final (player tail) k w ω).ops i = .update u τ) :
    let y := D.controller.final (player tail) k w ω
    let t := y.net.materialize (y.net.dag.past i)
    2 ≤ i ∧ Shape t ∧ τ = D.tape ω.1 u i ∧
      ∃ peer, t.key (!u) = some peer ∧
        (peer = D.initial ω.1 (!u) ∨ ∃ j ∈ y.net.dag.past i, 2 ≤ j ∧ j < i ∧
          y.ops j = .update (!u) (D.tape ω.1 (!u) j) ∧ peer = personal D ω.1 (!u) j) := by
  let y := D.controller.final (player tail) k w ω
  have h := final_ledger_open D k ω w ok
  have ne : i ≠ 1 := by
    rintro rfl
    have eq := (y.honest 1 seen).2
    change y.ops 1 = _ at up
    rw [up] at eq
    exact nomatch h.invitation.symm.trans eq
  have has := (h.updates i seen ne).1
  have sub := y.closed i seen
  have shape := (h.restrict sub has).materialize.shape
  obtain ⟨peer, key⟩ := shape.member (!u)
  refine ⟨y.net.dag.ranked has, shape, D.final_tape k ω w (player tail) seen up, peer, key, ?_⟩
  exact (leaf_origin_open D k ω w ok sub has key).imp_right fun ⟨j, hj, le, rest⟩ ↦
    ⟨j, hj, le, y.net.dag.ranked hj, rest⟩

end Proofs.BeeKEM.Security.Live.Series

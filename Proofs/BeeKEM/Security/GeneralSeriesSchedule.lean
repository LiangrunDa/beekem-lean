module

public import Proofs.BeeKEM.Security.GeneralSeriesEntry

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

open SingleChallenge IdealSecret

variable {P : Suite} {n : Nat} {Ω : Type}

def sawUpdate (u : Bool) (r : Request Bool) (reply : Pair.Response P n) : Bool :=
  match r with
  | .update x => x != u
  | .deliver _ _ x =>
    match reply with
    | .inl (.delivered i) => x != u && decide (2 ≤ i)
    | _ => false
  | _ => false

def onTime (u seen : Bool) : Request Bool → Prop
  | .compromise x => x = u ∨ seen = true
  | _ => True

def Timely (u seen : Bool) : Strategy Bool (Pair.Response P n) → Prop
  | .stop _ => True
  | .ask r next => onTime u seen r ∧ ∀ reply, Timely u (seen || sawUpdate u r reply) (next reply)

def Scheduled (u : Bool) (tail : Fork.Tail P n) : Prop :=
  ∀ h, Timely u false (tail h)

variable {u : Bool} {tail : Fork.Tail P n}

theorem Policy.scheduled (h : Policy tail) (u : Bool) : Scheduled u tail := by
  suffices ∀ a : Strategy Bool (Pair.Response P n), Admissible a → ∀ seen, Timely u seen a from
    fun msgs ↦ this _ (h msgs) false
  intro a ok
  induction a with
  | stop => exact fun _ ↦ trivial
  | ask r _ ih =>
    intro seen
    refine ⟨?_, fun y ↦ ih y (ok.2 y) _⟩
    cases r with
    | compromise => exact False.elim ok.1
    | _ => trivial

def ReceivedUpdate (st : State Bool Ω P) (x : Bool) : Prop :=
  ∃ i ∈ st.inbox x, 2 ≤ i

theorem ReceivedUpdate.later {x : Bool} {D : Data Bool Ω P n} {s t : State Bool Ω P}
    (h : ReceivedUpdate s x) (post : D.Progress s t) : ReceivedUpdate t x := by
  obtain ⟨i, hi, le⟩ := h
  exact ⟨i, post.inbox x hi, le⟩

theorem received_own {D : Data Bool Ω P n} {st : State Bool Ω P} {i : Nat}
    (hi : i ∈ (D.sample st).seen) : i ∈ st.inbox ((D.sample st).ops i).author := by
  rcases st with ⟨_, _ | g⟩
  · exact False.elim (Finset.notMem_empty _ hi)
  · exact g.mine i hi

variable (D : Data Bool Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem delivered_seen {st : LiveState Ω P} {a x : Bool} {c i : Nat}
    (delivered : (D.controller.source.game.call k ω st (.deliver a c x) none).reply =
      .inl (.delivered i)) :
    i ∈ (D.controller.source.game.call k ω st (.deliver a c x) none).state.1.1.inbox x := by
  rcases st with ⟨⟨⟨seed, _ | g⟩, used⟩, j⟩
  · have failed : (Reply.denied : Reply Bool P) = .delivered i := Sum.inl.inj delivered
    contradiction
  change Sum.inl (β := Option (Bits n)) (D.deliver seed g k a c x).answer.reply =
    .inl (.delivered i) at delivered
  change i ∈ (D.deliver seed g k a c x).answer.state.inbox x
  unfold Data.deliver at delivered ⊢
  split at delivered
  · have failed : (Reply.denied : Reply Bool P) = .delivered i := Sum.inl.inj delivered
    contradiction
  · rename_i e hit
    split at delivered
    · rename_i ready
      have eq : e = i := Reply.delivered.inj (Sum.inl.inj delivered)
      subst i
      rw [ite_eq_left ready]
      exact g.received_mem x e (Group.index_sound hit).1
    · have failed : (Reply.denied : Reply Bool P) = .delivered i := Sum.inl.inj delivered
      contradiction

theorem step_seen (st : LiveState Ω P) (j : Nat) (r : Request Bool)
    (reach : D.Progress ⟨ω.1, none⟩ st.1.1)
    (start : Active (D.initial ω.1) (personal D ω.1) st.1.1.project)
    (ok : AllowOpen r)
    (got : sawUpdate u r
      (D.controller.source.game.call k ω st r (if r.cost = 0 then none else some (w j))).reply =
        true) :
    ReceivedUpdate (D.controller.source.game.call k ω st r
      (if r.cost = 0 then none else some (w j))).state.1.1 (!u) := by
  cases r with
  | update x =>
    have ne : x ≠ u := by simpa [sawUpdate] using got
    have eq : x = !u := by cases x <;> cases u <;> first | rfl | exact (ne rfl).elim
    let ans := D.controller.source.game.call k ω st (.update x) none
    have now := Active.step_open (s := project st.1) (generated D ω.1) k start ok
    rw [projected D k ω reach (.update x) none] at now
    have book := now.ledger D
    obtain ⟨hi, rot⟩ := published_update D k ω st x start
    have own := received_own (D := D) (st := ans.state.1.1) hi
    rw [author_of_rotation hi rot] at own
    rw [← eq]
    have neFirst : ans.op ≠ 1 := by
      intro he
      change ((D.sample ans.state.1.1).net.msg ans.op).Rotates x at rot
      rw [he, book.invitation] at rot
      contradiction
    exact ⟨ans.op, own, (D.sample ans.state.1.1).net.dag.ranked (book.updates _ hi neFirst).1⟩
  | deliver a c x =>
    change sawUpdate u (.deliver a c x)
      (D.controller.source.game.call k ω st (.deliver a c x) none).reply = true at got
    cases answer : (D.controller.source.game.call k ω st (.deliver a c x) none).reply with
    | inr => rw [answer] at got; contradiction
    | inl reply =>
      rw [answer] at got
      cases reply with
      | delivered i =>
        obtain ⟨ne, le⟩ := (show x ≠ u ∧ 2 ≤ i by simpa [sawUpdate] using got)
        have eq : x = !u := by cases x <;> cases u <;> first | rfl | exact (ne rfl).elim
        rw [← eq]
        exact ⟨i, delivered_seen D k ω answer, le⟩
      | _ => contradiction
  | _ => contradiction

theorem timely_log {seen : Bool} (j : Nat) (st : LiveState Ω P)
    (a : Strategy Bool (Pair.Response P n)) (ok : AdmissibleOpen a) (time : Timely u seen a)
    (reach : D.Progress ⟨ω.1, none⟩ st.1.1)
    (start : Active (D.initial ω.1) (personal D ω.1) st.1.1.project)
    (known : seen = true → ReceivedUpdate st.1.1 (!u)) :
    ∀ s, Query.compromise (!u) s ∈ (D.controller.source.game.execute k ω w j st a).log →
      ∃ i ∈ s, 2 ≤ i := by
  induction a generalizing seen j st with
  | stop => exact fun _ h ↦ by contradiction
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    have now := Active.step_open (s := project st.1) (generated D ω.1) k start ok.1
    rw [projected D k ω reach r v] at now
    have step := D.call_progress k ω st r v
    intro s hx
    rcases List.mem_cons.mp hx with first | rest
    · change Query.compromise (!u) s = r.record ans at first
      cases r with
      | compromise x =>
        obtain ⟨rfl, rfl⟩ := Query.compromise.inj first
        exact known (time.1.resolve_left (fun he ↦ (Bool.not_eq_self u).mp he))
      | _ => contradiction
    · apply ih ans.reply (j + r.cost) ans.state (ok.2 ans.reply) (time.2 ans.reply)
        (reach.trans step) now _ s rest
      intro signal
      rw [Bool.or_eq_true] at signal
      rcases signal with old | new
      · exact (known old).later step
      · exact step_seen D k ω w st j r reach start ok.1 new

theorem scheduled_log (ok : PolicyOpen tail) (schedule : Scheduled u tail) :
    ∀ s, Query.compromise (!u) s ∈ (D.controller.source.game.run (player tail) k w ω).log →
      ∃ i ∈ s, 2 ≤ i := by
  let G := D.controller.source.game
  let start := G.init k ω
  let a := G.call k ω start.1 (.create false []) none
  let b := G.call k ω a.state (.add false true) none
  let c := G.call k ω b.state (.deliver false 2 true) none
  obtain ⟨progress, ready⟩ := afterInvite_ready D k ω
  have later := timely_log D k ω w 0 c.state (tail [start.2, a.reply, b.reply, c.reply])
    (ok _) (schedule _) progress ready (by simp)
  intro s hi
  rcases List.mem_cons.mp hi with h | hi
  · contradiction
  rcases List.mem_cons.mp hi with h | hi
  · contradiction
  rcases List.mem_cons.mp hi with h | hi
  · contradiction
  exact later _ hi

theorem scheduled_ready (ok : PolicyOpen tail) (schedule : Scheduled u tail) (e : Nat) :
    PeerReady (D.controller.final (player tail) k w ω).net
      (D.controller.source.game.run (player tail) k w ω).log k e u := by
  apply PeerReady.of_later_event (final_ledger_open D k ω w ok) (rotations_open D k ω w ok)
  intro s hx _
  obtain ⟨i, hi, le⟩ := scheduled_log D k ω w ok schedule s hx
  exact ⟨i, hi, (archive_record D k ω w ok hx).subset hi, by omega⟩

end Proofs.BeeKEM.Security.Live.Series

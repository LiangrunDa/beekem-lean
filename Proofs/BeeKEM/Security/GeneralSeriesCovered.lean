module

public import Proofs.BeeKEM.Security.GeneralSeriesCounters

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

open SingleChallenge IdealSecret

variable {P : Suite} {n : Nat} {Ω : Type} {u : Bool} {tail : Fork.Tail P n}

def CoveredQueries (u : Bool) (tail : Fork.Tail P n) : Prop :=
  Scheduled u tail ∨ PeerFirst u tail ∨ Sole (!u) (player tail) ∨ Audited u tail

variable (D : Data Bool Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    {e ctr : Nat} {τ : Tape P}

namespace Counters

theorem marked_initial {s : Counters} {st : LiveState Ω P} {r : Request Bool} {v : Option Bool}
    (valid : Valid D st.1.1 u s)
    (query : Query.compromise (!u) {1} = r.record (D.controller.source.game.call k ω st r v)) :
    beforeUpdate u s.peerReceived r = true := by
  cases r with
  | compromise x =>
    obtain ⟨rfl, eq⟩ := Query.compromise.inj query
    have inbox : st.1.1.inbox (!u) = {1} :=
      (show (D.snapshot st.1.1 k (!u)).seen = _ from
        (compromise_answer D k ω st v (!u)).2.symm.trans eq.symm)
    have cold : s.peerReceived = false := by
      by_contra! warm
      obtain ⟨i, hi, le⟩ := valid.peerReceived (by simpa using warm)
      rw [inbox] at hi
      have := Finset.mem_singleton.mp hi
      omega
    simp [beforeUpdate, cold]
  | _ => contradiction

theorem listed_past {s : Counters} {st : LiveState Ω P} {r : Request Bool} {v : Option Bool}
    (valid : Valid D st.1.1 u s)
    (query : Query.challenge u ctr e = r.record (D.controller.source.game.call k ω st r v))
    (listed : unlisted u s.entries r = false) :
    e ∈ (D.sample st.1.1).seen ∧
      UpdatedAt (D.sample st.1.1).net ((D.sample st.1.1).net.dag.past e) (!u) := by
  cases r with
  | challenge x c =>
    obtain ⟨rfl, rfl, eq⟩ := Query.challenge.inj query
    have mem : ctr ∈ s.entries := by simpa [unlisted] using listed
    obtain ⟨i, index, rot⟩ := valid.entries ctr mem
    have op : (D.controller.source.game.call k ω st (.challenge u ctr) v).op = i := by
      rcases v with _ | (_ | _) <;> change (st.1.1.index u ctr).getD 0 = i <;> rw [index] <;> rfl
    obtain rfl := eq.trans op
    exact ⟨(D.resolves _ index).1, rot⟩
  | _ => contradiction

theorem accepted_log {s : Counters} (j : Nat) (st : LiveState Ω P)
    (a : Strategy Bool (Pair.Response P n)) (ok : AdmissibleOpen a) (audit : Accepts u s a)
    (reach : D.Progress ⟨ω.1, none⟩ st.1.1)
    (active : Active (D.initial ω.1) (personal D ω.1) st.1.1.project)
    (valid : Valid D st.1.1 u s) :
    let y := D.sample (D.controller.source.game.finish k ω w j st a).1.1
    let qs := (D.controller.source.game.execute k ω w j st a).log
    s.initialCompromise = true ∨ Query.compromise (!u) {1} ∈ qs →
      s.unlistedChallenge = false ∧
        ∀ c i, Query.challenge u c i ∈ qs → UpdatedAt y.net (y.net.dag.past i) (!u) := by
  induction a generalizing s j st with
  | stop =>
    intro y qs cold
    exact ⟨audit (cold.resolve_right (by simp [qs, Game.execute])),
      fun _ _ h ↦ by simp [qs, Game.execute] at h⟩
  | ask r nextStrategy ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    have now := Active.step_open (s := project st.1) (generated D ω.1) k active ok.1
    rw [projected D k ω reach r v] at now
    have step := D.call_progress k ω st r v
    have nextValid := valid_next D k ω w st j r active reach ok.1 valid
    intro y qs cold
    have still : (s.next u r ans.reply).initialCompromise = true ∨
        Query.compromise (!u) {1} ∈ (D.controller.source.game.execute k ω w
          (j + r.cost) ans.state (nextStrategy ans.reply)).log := by
      simp only [next, Bool.or_eq_true]
      rcases cold with old | here
      · exact .inl (.inl old)
      rcases List.mem_cons.mp here with head | rest
      · exact .inl (.inr (marked_initial D k ω (st := st) (r := r) (v := v) valid head))
      · exact .inr rest
    obtain ⟨checked, later⟩ := ih ans.reply (j + r.cost) ans.state (ok.2 ans.reply)
      (audit ans.reply) (reach.trans step) now nextValid still
    simp only [next, Bool.or_eq_false_iff] at checked
    refine ⟨checked.1, ?_⟩
    intro c i target
    rcases List.mem_cons.mp target with head | rest
    · obtain ⟨hi, past⟩ := listed_past D k ω (st := st) (r := r) (v := v) valid head checked.2
      exact updated_past (D.finish_progress k ω w j st (.ask r nextStrategy)) hi past
    · exact later c i rest

end Counters

theorem audited_ready (ok : PolicyOpen tail) (audit : Audited u tail)
    (challenge : Query.challenge u ctr e ∈ (D.controller.source.game.run (player tail) k w ω).log) :
    PeerReady (D.controller.final (player tail) k w ω).net
      (D.controller.source.game.run (player tail) k w ω).log k e u := by
  apply (peerReady_iff D k ω w ok).mpr
  intro _ early
  let G := D.controller.source.game
  let start := G.init k ω
  let a := G.call k ω start.1 (.create false []) none
  let b := G.call k ω a.state (.add false true) none
  let c := G.call k ω b.state (.deliver false 2 true) none
  obtain ⟨progress, ready⟩ := afterInvite_ready D k ω
  have rest := Counters.accepted_log D k ω w 0 c.state
    (tail [start.2, a.reply, b.reply, c.reply]) (ok _) (audit _)
    progress ready (Counters.valid_start D _ u)
  rcases List.mem_cons.mp early with h | early
  · contradiction
  rcases List.mem_cons.mp early with h | early
  · contradiction
  rcases List.mem_cons.mp early with h | early
  · contradiction
  rcases List.mem_cons.mp challenge with h | challenge
  · contradiction
  rcases List.mem_cons.mp challenge with h | challenge
  · contradiction
  rcases List.mem_cons.mp challenge with h | challenge
  · contradiction
  exact (rest (.inr early)).2 ctr e challenge

theorem directed_log {R S : Type} {G : Game Bool Ω S R} {k c i : Nat} {w : Nat → Bool}
    {ω : Ω} {j : Nat} {st : S} {a : Strategy Bool R} (only : Directed (!u) a) :
    Query.challenge u c i ∉ (G.execute k ω w j st a).log := by
  induction a generalizing j st with
  | stop => exact fun h ↦ by contradiction
  | ask r next ih =>
    intro h
    rcases List.mem_cons.mp h with first | rest
    · cases r with
      | challenge x count =>
        have own : x = !u := only.1
        have eq : u = x := (Query.challenge.inj first).1
        exact (Bool.not_eq_self u).mp (own.symm.trans eq.symm)
      | _ => contradiction
    · exact ih _ (j := j + r.cost) (st := _) (only.2 _) rest

theorem covered_ready (ok : PolicyOpen tail) (cover : CoveredQueries u tail)
    (present : e ∈ (D.controller.final (player tail) k w ω).seen)
    (up : (D.controller.final (player tail) k w ω).ops e = .update u τ)
    (challenge : Query.challenge u ctr e ∈ (D.controller.source.game.run (player tail) k w ω).log) :
    PeerReady (D.controller.final (player tail) k w ω).net
      (D.controller.source.game.run (player tail) k w ω).log k e u := by
  rcases cover with time | first | other | audit
  · exact scheduled_ready D k ω w ok time e
  · exact peerFirst_ready D k ω w ok first present up
  · let start := D.controller.source.game.init k ω
    exact False.elim (directed_log (G := D.controller.source.game) (k := k) (ω := ω)
      (w := w) (j := 0) (st := start.1) (other start.2) challenge)
  · exact audited_ready D k ω w ok audit challenge

end Proofs.BeeKEM.Security.Live.Series

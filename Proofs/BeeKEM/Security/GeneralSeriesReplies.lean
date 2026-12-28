module

public import Proofs.BeeKEM.Security.GeneralSeriesWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

open SingleChallenge IdealSecret

variable {P : Suite} {n : Nat} {Ω : Type}
  (D : Data Bool Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

def snapshotReply (r : Request Bool) (reply : Pair.Response P n) : List (Bool × Snapshot Bool P) :=
  match r with
  | .compromise x =>
    match reply with
    | .inl (.snapshot z) => [(x, z)]
    | _ => []
  | _ => []

def snapshotsFrom (j : Nat) (st : LiveState Ω P) :
    Strategy Bool (Pair.Response P n) → List (Bool × Snapshot Bool P)
  | .stop _ => []
  | .ask r next =>
    let a := D.controller.source.game.call k ω st r (if r.cost = 0 then none else some (w j))
    snapshotReply r a.reply ++ snapshotsFrom (j + r.cost) a.state (next a.reply)

def snapshots (A : Game.Player Bool (Pair.Response P n)) : List (Bool × Snapshot Bool P) :=
  let start := D.controller.source.game.init k ω
  snapshotsFrom D k ω w 0 start.1 (A start.2)

theorem compromise_answer (st : LiveState Ω P) (v : Option Bool) (u : Bool) :
    let ans := D.controller.source.game.call k ω st (.compromise u) v
    ans.reply = .inl (.snapshot (D.snapshot st.1.1 k u)) ∧
      ans.seen = (D.snapshot st.1.1 k u).seen := by
  rcases v with _ | (_ | _) <;> exact ⟨rfl, rfl⟩

theorem snapshot_record (st : LiveState Ω P) (r : Request Bool) (v : Option Bool)
    (x : Bool) (s : View) :
    let ans := D.controller.source.game.call k ω st r v
    Query.compromise x s = r.record ans ↔
      ∃ z, (x, z) ∈ snapshotReply r ans.reply ∧ z.seen = s := by
  cases r with
  | compromise u =>
    obtain ⟨reply, seen⟩ := compromise_answer D k ω st v u
    simp [Request.record, reply, seen, snapshotReply, eq_comm]
  | _ => simp [Request.record, snapshotReply]

theorem snapshotsFrom_iff (j : Nat) (st : LiveState Ω P)
    (a : Strategy Bool (Pair.Response P n)) (x : Bool) (s : View) :
    Query.compromise x s ∈ (D.controller.source.game.execute k ω w j st a).log ↔
      ∃ z, (x, z) ∈ snapshotsFrom D k ω w j st a ∧ z.seen = s := by
  induction a generalizing j st with
  | stop => simp [Game.execute, snapshotsFrom]
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    simp only [Game.execute, Transcript.record, snapshotsFrom, List.mem_cons, List.mem_append]
    have first := snapshot_record D k ω st r v x s
    dsimp only at first
    rw [first, ih ans.reply (j + r.cost) ans.state]
    simp only [or_and_right, exists_or, ans, v]

theorem snapshots_iff (A : Game.Player Bool (Pair.Response P n)) (x : Bool) (s : View) :
    Query.compromise x s ∈ (D.controller.source.game.run A k w ω).log ↔
      ∃ z, (x, z) ∈ snapshots D k ω w A ∧ z.seen = s :=
  snapshotsFrom_iff D k ω w _ _ _ _ _

theorem published_update (st : LiveState Ω P) (u : Bool)
    (start : Active (D.initial ω.1) (personal D ω.1) st.1.1.project) :
    let a := D.controller.source.game.call k ω st (.update u) none
    let y := D.sample a.state.1.1
    a.op ∈ y.seen ∧ (y.net.msg a.op).Rotates u := by
  obtain ⟨g, hg, ready⟩ := start.private_ready
  rcases st with ⟨⟨⟨seed, group⟩, used⟩, j⟩
  change group = some g at hg
  subst group
  let action := Action.update u (D.tape seed u g.rank)
  have legal : action.Enabled (g.tree action.author) := (ready.local_view u).shape.member u
  have ok := (g.permitted_iff action).mpr ⟨legal, by simp [action, Action.Removes]⟩
  change (D.transition k ⟨seed, some g⟩ (.update u)).answer.op ∈
    (D.sample (D.transition k ⟨seed, some g⟩ (.update u)).answer.state).seen ∧
      ((D.sample (D.transition k ⟨seed, some g⟩ (.update u)).answer.state).net.msg
        (D.transition k ⟨seed, some g⟩ (.update u)).answer.op).Rotates u
  erw [Data.transition, Data.issue, dite_eq_left ok]
  change g.rank ∈ insert g.rank g.whole.seen ∧ ((g.network action).msg g.rank).Rotates u
  rw [g.msg_new]
  exact ⟨Finset.mem_insert_self .., rfl⟩

structure Recorded (y : Sample Bool P) (k : Nat) (qs : List (Query Bool))
    (zs : List (Bool × Snapshot Bool P)) : Prop where
  rotates : ∀ u i, Query.update u i ∈ qs → i ∈ y.seen ∧ (y.net.msg i).Rotates u
  wallet : ∀ u z, (u, z) ∈ zs → WalletAt y k u z

theorem recordedFrom (j : Nat) (st : LiveState Ω P)
    (a : Strategy Bool (Pair.Response P n)) (ok : AdmissibleOpen a)
    (reach : D.Progress ⟨ω.1, none⟩ st.1.1)
    (start : Active (D.initial ω.1) (personal D ω.1) st.1.1.project) :
    Recorded (D.sample (D.controller.source.game.finish k ω w j st a).1.1) k
      (D.controller.source.game.execute k ω w j st a).log (snapshotsFrom D k ω w j st a) := by
  induction a generalizing j st with
  | stop => exact ⟨fun _ _ h ↦ by contradiction, fun _ _ h ↦ by contradiction⟩
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    have now := Active.step_open (s := project st.1) (generated D ω.1) k start ok.1
    rw [projected D k ω reach r v] at now
    have step := D.call_progress k ω st r v
    have rest := ih ans.reply (j + r.cost) ans.state (ok.2 ans.reply) (reach.trans step) now
    have later := D.finish_progress k ω w (j + r.cost) ans.state (next ans.reply)
    constructor
    · intro u i hi
      rcases List.mem_cons.mp hi with first | tail
      · change Query.update u i = r.record ans at first
        cases r with
        | update b =>
          obtain ⟨rfl, rfl⟩ := Query.update.inj first
          obtain ⟨mem, rot⟩ := published_update D k ω st u start
          obtain ⟨seen, eq⟩ := later.extendsSample.retained _ mem
          exact ⟨seen, eq.symm ▸ rot⟩
        | _ => contradiction
      · exact rest.rotates u i tail
    · intro u z hz
      rw [snapshotsFrom, List.mem_append] at hz
      rcases hz with first | tail
      · cases r with
        | compromise b =>
          obtain ⟨reply, _⟩ := compromise_answer D k ω st v b
          rw [reply, snapshotReply, List.mem_singleton] at first
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj first
          have active := finish_active_open D k ω w ans.state (j + (Request.compromise u).cost)
            (next ans.reply) (ok.2 ans.reply) (reach.trans step) now
          exact start.wallet (step.trans later) (active.ledger D) u k
        | _ => contradiction
      · exact rest.wallet u z tail

variable {tail : Fork.Tail P n}

theorem recorded (ok : PolicyOpen tail) :
    Recorded (D.controller.final (player tail) k w ω) k
      (D.controller.source.game.run (player tail) k w ω).log
      (snapshots D k ω w (player tail)) := by
  let G := D.controller.source.game
  let start := G.init k ω
  let a := G.call k ω start.1 (.create false []) none
  let b := G.call k ω a.state (.add false true) none
  let c := G.call k ω b.state (.deliver false 2 true) none
  obtain ⟨progress, ready⟩ := afterInvite_ready D k ω
  have later := recordedFrom D k ω w 0 c.state (tail [start.2, a.reply, b.reply, c.reply])
    (ok _) progress ready
  refine ⟨?_, later.wallet⟩
  intro u i hi
  rcases List.mem_cons.mp hi with h | hi
  · contradiction
  rcases List.mem_cons.mp hi with h | hi
  · contradiction
  rcases List.mem_cons.mp hi with h | hi
  · contradiction
  exact later.rotates u i hi

end Proofs.BeeKEM.Security.Live.Series

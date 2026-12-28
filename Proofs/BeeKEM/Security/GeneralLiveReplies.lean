module

public import Proofs.BeeKEM.Security.GeneralLiveWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

open SingleChallenge IdealSecret

abbrev Response (U : Type) (P : Suite) (n : Nat) := Controller.Reply n (Reply U P)
abbrev Machine (U Ω : Type) [DecidableEq U] (P : Suite) :=
  Controller.State U (State U Ω P) × Nat

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
  (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

def snapshotReply (r : Request U) (reply : Response U P n) : List (U × Snapshot U P) :=
  match r with
  | .compromise x =>
    match reply with
    | .inl (.snapshot z) => [(x, z)]
    | _ => []
  | _ => []

def snapshotsFrom (j : Nat) (st : Machine U Ω P) :
    Strategy U (Response U P n) → List (U × Snapshot U P)
  | .stop _ => []
  | .ask r next =>
    let a := D.controller.source.game.call k ω st r (if r.cost = 0 then none else some (w j))
    snapshotReply r a.reply ++ snapshotsFrom (j + r.cost) a.state (next a.reply)

def snapshots (A : Game.Player U (Response U P n)) : List (U × Snapshot U P) :=
  let start := D.controller.source.game.init k ω
  snapshotsFrom D k ω w 0 start.1 (A start.2)

theorem compromise_answer (st : Machine U Ω P) (v : Option Bool) (u : U) :
    let ans := D.controller.source.game.call k ω st (.compromise u) v
    ans.reply = .inl (.snapshot (D.snapshot st.1.1 k u)) ∧
      ans.seen = (D.snapshot st.1.1 k u).seen := by
  rcases v with _ | (_ | _) <;> exact ⟨rfl, rfl⟩

theorem snapshot_record (st : Machine U Ω P) (r : Request U) (v : Option Bool)
    (x : U) (s : View) :
    let ans := D.controller.source.game.call k ω st r v
    Query.compromise x s = r.record ans ↔
      ∃ z, (x, z) ∈ snapshotReply r ans.reply ∧ z.seen = s := by
  cases r with
  | compromise u =>
    obtain ⟨reply, seen⟩ := compromise_answer D k ω st v u
    simp [Request.record, reply, seen, snapshotReply, eq_comm]
  | _ => simp [Request.record, snapshotReply]

theorem snapshotsFrom_iff (j : Nat) (st : Machine U Ω P)
    (a : Strategy U (Response U P n)) (x : U) (s : View) :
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

theorem snapshots_iff (A : Game.Player U (Response U P n)) (x : U) (s : View) :
    Query.compromise x s ∈ (D.controller.source.game.run A k w ω).log ↔
      ∃ z, (x, z) ∈ snapshots D k ω w A ∧ z.seen = s :=
  snapshotsFrom_iff D k ω w _ _ _ _ _

theorem issue_result (st : Machine U Ω P) (u : U) :
    let a := D.controller.source.game.call k ω st (.update u) none
    let y := D.sample a.state.1.1
    a.op = 0 ∨ a.op ∈ y.seen ∧ (y.net.msg a.op).Rotates u := by
  rcases st with ⟨⟨⟨seed, _ | g⟩, used⟩, j⟩
  · exact .inl rfl
  · let a := (D.transition k ⟨seed, some g⟩ (.update u)).answer
    change a.op = 0 ∨ a.op ∈ (D.sample a.state).seen ∧ ((D.sample a.state).net.msg a.op).Rotates u
    unfold a
    erw [Data.transition, Data.issue]
    split
    · let action := Action.update u (D.tape seed u g.rank)
      right
      change g.rank ∈ insert g.rank g.whole.seen ∧ ((g.network action).msg g.rank).Rotates u
      rw [g.msg_new]
      exact ⟨Finset.mem_insert_self .., rfl⟩
    · exact .inl rfl

structure Recorded (D : Data U Ω P n) (seed : Ω) (y : Sample U P) (k : Nat)
    (qs : List (Query U)) (zs : List (U × Snapshot U P)) : Prop where
  updates : ∀ u i, Query.update u i ∈ qs → i = 0 ∨ i ∈ y.seen ∧ (y.net.msg i).Rotates u
  capture : ∀ u z, (u, z) ∈ zs → Captured D seed y k u z

theorem recordedFrom (j : Nat) (st : Machine U Ω P) (a : Strategy U (Response U P n))
    (src : D.Sourced st.1.1) (seed : st.1.1.seed = ω.1) :
    Recorded D ω.1 (D.sample (D.controller.source.game.finish k ω w j st a).1.1) k
      (D.controller.source.game.execute k ω w j st a).log (snapshotsFrom D k ω w j st a) := by
  induction a generalizing j st with
  | stop => exact ⟨fun _ _ h ↦ by contradiction, fun _ _ h ↦ by contradiction⟩
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    have step := D.call_progress k ω st r v
    have rest := ih ans.reply (j + r.cost) ans.state (step.sourced src) (step.seed.trans seed)
    have later := D.finish_progress k ω w (j + r.cost) ans.state (next ans.reply)
    constructor
    · intro u i hi
      rcases List.mem_cons.mp hi with first | tail
      · change Query.update u i = r.record ans at first
        cases r with
        | update b =>
          obtain ⟨rfl, rfl⟩ := Query.update.inj first
          rcases issue_result D k ω st u with zero | ⟨mem, rot⟩
          · exact .inl zero
          · obtain ⟨seen, eq⟩ := later.extendsSample.retained _ mem
            exact .inr ⟨seen, eq.symm ▸ rot⟩
        | _ => contradiction
      · exact rest.updates u i tail
    · intro u z hz
      rw [snapshotsFrom, List.mem_append] at hz
      rcases hz with first | tail
      · cases r with
        | compromise b =>
          obtain ⟨reply, _⟩ := compromise_answer D k ω st v b
          rw [reply, snapshotReply, List.mem_singleton] at first
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj first
          rw [← seed]
          exact captured src (step.trans later) u k
        | _ => contradiction
      · exact rest.capture u z tail

theorem recorded (A : Game.Player U (Response U P n)) :
    Recorded D ω.1 (D.controller.final A k w ω) k
      (D.controller.source.game.run A k w ω).log (snapshots D k ω w A) :=
  recordedFrom D k ω w 0 (D.controller.source.game.init k ω).1
    (A (D.controller.source.game.init k ω).2) (D.empty_sourced ω.1) rfl

end Proofs.BeeKEM.Security.Live.Archive

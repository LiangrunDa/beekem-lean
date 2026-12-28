module

public import Proofs.BeeKEM.Security.GeneralSeriesInitial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

open SingleChallenge IdealSecret

variable {P : Suite} {n : Nat} {Ω : Type} {u : Bool} {tail : Fork.Tail P n}

def gotPeer (u : Bool) (r : Request Bool) (reply : Pair.Response P n) : Bool :=
  match r with
  | .deliver a _ x =>
    match reply with
    | .inl (.delivered i) => decide (a = !u ∧ x = u ∧ 2 ≤ i)
    | _ => false
  | _ => false

def afterPeer (u seen : Bool) : Request Bool → Prop
  | .update x => x = u → seen = true
  | _ => True

def Waits (u seen : Bool) : Strategy Bool (Pair.Response P n) → Prop
  | .stop _ => True
  | .ask r next => afterPeer u seen r ∧ ∀ z, Waits u (seen || gotPeer u r z) (next z)

def PeerFirst (u : Bool) (tail : Fork.Tail P n) : Prop :=
  ∀ h, Waits u false (tail h)

theorem Waits.after (u : Bool) (a : Strategy Bool (Pair.Response P n)) :
    Waits u true a := by
  induction a with
  | stop => trivial
  | ask r _ ih =>
    refine ⟨?_, fun z ↦ ih z⟩
    cases r with
    | update => exact fun _ ↦ rfl
    | _ => trivial

variable {D : Data Bool Ω P n} {st later : State Bool Ω P}

theorem inbox_sub (D : Data Bool Ω P n) (st : State Bool Ω P) (x : Bool) :
    st.inbox x ⊆ (D.sample st).seen := by
  rcases st with ⟨_, _ | g⟩
  · exact Finset.empty_subset _
  · exact g.sub x

theorem updated_later {x : Bool} {s v : View} (post : D.Progress st later)
    (prior : UpdatedAt (D.sample st).net s x) (sub : s ⊆ (D.sample st).seen)
    (kept : s ⊆ v) : UpdatedAt (D.sample later).net v x := by
  obtain ⟨i, hi, rot⟩ := prior
  exact ⟨i, kept hi, by rw [(post.extendsSample.retained i (sub hi)).2]; exact rot⟩

theorem updated_past {x : Bool} {e : Nat} (post : D.Progress st later)
    (mem : e ∈ (D.sample st).seen)
    (prior : UpdatedAt (D.sample st).net ((D.sample st).net.dag.past e) x) :
    UpdatedAt (D.sample later).net ((D.sample later).net.dag.past e) x := by
  rw [post.extendsSample.past e mem]
  exact updated_later post prior ((D.sample st).closed e mem) (Finset.Subset.refl _)

def ReceivedPeer (D : Data Bool Ω P n) (st : State Bool Ω P) (u : Bool) : Prop :=
  UpdatedAt (D.sample st).net (st.inbox u) (!u)

theorem ReceivedPeer.progress (h : ReceivedPeer D st u) (post : D.Progress st later) :
    ReceivedPeer D later u :=
  updated_later post h (inbox_sub D st u) (post.inbox u)

variable (D : Data Bool Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem delivered_index {s : LiveState Ω P} {a x : Bool} {c i : Nat}
    (delivered : (D.controller.source.game.call k ω s (.deliver a c x) none).reply =
      .inl (.delivered i)) : s.1.1.index a c = some i := by
  rcases s with ⟨⟨⟨seed, _ | g⟩, used⟩, j⟩
  · have failed : (Reply.denied : Reply Bool P) = .delivered i := Sum.inl.inj delivered
    contradiction
  change Sum.inl (β := Option (Bits n)) (D.deliver seed g k a c x).answer.reply =
    .inl (.delivered i) at delivered
  unfold Data.deliver at delivered
  split at delivered
  · have failed : (Reply.denied : Reply Bool P) = .delivered i := Sum.inl.inj delivered
    contradiction
  · rename_i e hit
    split at delivered
    · have eq : e = i := Reply.delivered.inj (Sum.inl.inj delivered)
      exact eq ▸ hit
    · have failed : (Reply.denied : Reply Bool P) = .delivered i := Sum.inl.inj delivered
      contradiction

theorem received_peer {s : LiveState Ω P} {c i : Nat}
    (start : Active (D.initial ω.1) (personal D ω.1) s.1.1.project)
    (delivered : (D.controller.source.game.call k ω s (.deliver (!u) c u) none).reply =
      .inl (.delivered i)) (le : 2 ≤ i) :
    ReceivedPeer D (D.controller.source.game.call k ω s (.deliver (!u) c u) none).state.1.1 u := by
  obtain ⟨mem, own⟩ := D.resolves _ (delivered_index D k ω delivered)
  have book := start.ledger D
  obtain ⟨_, x, path, ds, eq, _⟩ := book.updates i mem (by omega)
  have rotation : ((D.sample s.1.1).net.msg i).Rotates x := by rw [eq]; rfl
  have same := (author_of_rotation mem rotation).symm.trans own
  have post := D.call_progress k ω s (.deliver (!u) c u) none
  refine ⟨i, delivered_seen D k ω delivered, ?_⟩
  rw [(post.extendsSample.retained i mem).2]
  exact same ▸ rotation

theorem gotPeer_step (s : LiveState Ω P) (j : Nat) (r : Request Bool)
    (start : Active (D.initial ω.1) (personal D ω.1) s.1.1.project)
    (got : gotPeer u r
      (D.controller.source.game.call k ω s r (if r.cost = 0 then none else some (w j))).reply =
        true) :
    ReceivedPeer D (D.controller.source.game.call k ω s r
      (if r.cost = 0 then none else some (w j))).state.1.1 u := by
  cases r with
  | deliver a c x =>
    change gotPeer u (.deliver a c x)
      (D.controller.source.game.call k ω s (.deliver a c x) none).reply = true at got
    cases answer : (D.controller.source.game.call k ω s (.deliver a c x) none).reply with
    | inr => rw [answer] at got; contradiction
    | inl reply =>
      rw [answer] at got
      cases reply with
      | delivered i =>
        obtain ⟨ha, hx, le⟩ := (show a = !u ∧ x = u ∧ 2 ≤ i by simpa [gotPeer] using got)
        subst a x
        exact received_peer D k ω start answer le
      | _ => contradiction
  | _ => contradiction

theorem sent_past (s : LiveState Ω P) (u : Bool)
    (start : Active (D.initial ω.1) (personal D ω.1) s.1.1.project) :
    let a := D.controller.source.game.call k ω s (.update u) none
    (D.sample a.state.1.1).net.dag.past a.op = s.1.1.inbox u := by
  obtain ⟨g, hg, ready⟩ := start.private_ready
  rcases s with ⟨⟨⟨seed, group⟩, used⟩, j⟩
  change group = some g at hg
  subst group
  let action := Action.update u (D.tape seed u g.rank)
  have legal : action.Enabled (g.tree action.author) := (ready.local_view u).shape.member u
  have ok := (g.permitted_iff action).mpr ⟨legal, by simp [action, Action.Removes]⟩
  change (D.sample (D.transition k ⟨seed, some g⟩ (.update u)).answer.state).net.dag.past
    (D.transition k ⟨seed, some g⟩ (.update u)).answer.op = g.inbox u
  erw [Data.transition, Data.issue, dite_eq_left ok]
  exact g.past_new action

theorem waited_log {seen : Bool} (j : Nat) (st : LiveState Ω P)
    (a : Strategy Bool (Pair.Response P n)) (ok : AdmissibleOpen a) (time : Waits u seen a)
    (reach : D.Progress ⟨ω.1, none⟩ st.1.1)
    (start : Active (D.initial ω.1) (personal D ω.1) st.1.1.project)
    (known : seen = true → ReceivedPeer D st.1.1 u) :
    let y := D.sample (D.controller.source.game.finish k ω w j st a).1.1
    ∀ e, Query.update u e ∈ (D.controller.source.game.execute k ω w j st a).log →
      UpdatedAt y.net (y.net.dag.past e) (!u) := by
  induction a generalizing seen j st with
  | stop => exact fun _ h ↦ by contradiction
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    have now := Active.step_open (s := project st.1) (generated D ω.1) k start ok.1
    rw [projected D k ω reach r v] at now
    have step := D.call_progress k ω st r v
    intro y e he
    rcases List.mem_cons.mp he with first | rest
    · change Query.update u e = r.record ans at first
      cases r with
      | update x =>
        obtain ⟨rfl, rfl⟩ := Query.update.inj first
        have post := D.finish_progress k ω w (j + (Request.update u).cost) ans.state
          (next ans.reply)
        have old := known (time.1 rfl)
        have hi : ans.op ∈ (D.sample ans.state.1.1).seen := (published_update D k ω st u start).1
        apply updated_past post hi
        have eq : (D.sample ans.state.1.1).net.dag.past ans.op = st.1.1.inbox u :=
          sent_past D k ω st u start
        rw [eq]
        exact updated_later step old (inbox_sub D st.1.1 u) (Finset.Subset.refl _)
      | _ => contradiction
    · apply ih ans.reply (j + r.cost) ans.state (ok.2 ans.reply) (time.2 ans.reply)
        (reach.trans step) now _ e rest
      intro signal
      rw [Bool.or_eq_true] at signal
      exact signal.elim (fun old ↦ (known old).progress step)
        (gotPeer_step D k ω w st j r start)

theorem peerFirst_log (ok : PolicyOpen tail) (schedule : PeerFirst u tail) :
    let y := D.controller.final (player tail) k w ω
    ∀ e, Query.update u e ∈ (D.controller.source.game.run (player tail) k w ω).log →
      UpdatedAt y.net (y.net.dag.past e) (!u) := by
  let G := D.controller.source.game
  let start := G.init k ω
  let a := G.call k ω start.1 (.create false []) none
  let b := G.call k ω a.state (.add false true) none
  let c := G.call k ω b.state (.deliver false 2 true) none
  obtain ⟨progress, ready⟩ := afterInvite_ready D k ω
  have after := waited_log D k ω w 0 c.state (tail [start.2, a.reply, b.reply, c.reply])
    (ok _) (schedule _) progress ready (by simp)
  intro y e hi
  rcases List.mem_cons.mp hi with h | hi
  · contradiction
  rcases List.mem_cons.mp hi with h | hi
  · contradiction
  rcases List.mem_cons.mp hi with h | hi
  · contradiction
  exact after e hi

theorem peerFirst_ready {e : Nat} {τ : Tape P}
    (ok : PolicyOpen tail) (schedule : PeerFirst u tail)
    (present : e ∈ (D.controller.final (player tail) k w ω).seen)
    (up : (D.controller.final (player tail) k w ω).ops e = .update u τ) :
    PeerReady (D.controller.final (player tail) k w ω).net
      (D.controller.source.game.run (player tail) k w ω).log k e u := by
  have msg := ((D.controller.final (player tail) k w ω).honest _ present).2
  rw [up, Action.send] at msg
  have logged := (rotations_open D k ω w ok e present u).mpr (by rw [msg]; rfl)
  exact PeerReady.of_rotation (peerFirst_log D k ω w ok schedule e logged)

theorem schedule_or_peerFirst {e : Nat} {τ : Tape P}
    (ok : PolicyOpen tail) (schedule : Scheduled u tail ∨ PeerFirst u tail)
    (present : e ∈ (D.controller.final (player tail) k w ω).seen)
    (up : (D.controller.final (player tail) k w ω).ops e = .update u τ) :
    PeerReady (D.controller.final (player tail) k w ω).net
      (D.controller.source.game.run (player tail) k w ω).log k e u :=
  schedule.elim (fun time ↦ scheduled_ready D k ω w ok time e)
    (fun time ↦ peerFirst_ready D k ω w ok time present up)

end Proofs.BeeKEM.Security.Live.Series

module

public import Proofs.BeeKEM.Security.GeneralSeriesRotation
public import Proofs.BeeKEM.Security.LiveOpenAuthor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

open SingleChallenge IdealSecret

variable {P : Suite} {n : Nat} {Ω : Type} {u : Bool}

structure Counters where
  received : Bool
  peerReceived : Bool
  entries : Finset Nat
  initialCompromise : Bool
  unlistedChallenge : Bool

namespace Counters

def start : Counters := ⟨false, false, ∅, false, false⟩

def published (u received : Bool) (r : Request Bool) (z : Pair.Response P n) : Finset Nat :=
  match r with
  | .update x =>
    match z with
    | .inl (.published c _) => if x = u ∧ received = true then {c} else ∅
    | _ => ∅
  | _ => ∅

def beforeUpdate (u seen : Bool) : Request Bool → Bool
  | .compromise x => decide (x = !u ∧ seen = false)
  | _ => false

def unlisted (u : Bool) (entries : Finset Nat) : Request Bool → Bool
  | .challenge x c => decide (x = u ∧ c ∉ entries)
  | _ => false

def next (s : Counters) (u : Bool) (r : Request Bool) (z : Pair.Response P n) : Counters where
  received := s.received || gotPeer u r z
  peerReceived := s.peerReceived || sawUpdate u r z
  entries := s.entries ∪ published u s.received r z
  initialCompromise := s.initialCompromise || beforeUpdate u s.peerReceived r
  unlistedChallenge := s.unlistedChallenge || unlisted u s.entries r

def Accepts (u : Bool) (s : Counters) : Strategy Bool (Pair.Response P n) → Prop
  | .stop _ => s.initialCompromise = true → s.unlistedChallenge = false
  | .ask r nextStrategy => ∀ z, Accepts u (s.next u r z) (nextStrategy z)

structure Valid (D : Data Bool Ω P n) (st : State Bool Ω P) (u : Bool) (s : Counters) : Prop where
  received : s.received = true → ReceivedPeer D st u
  peerReceived : s.peerReceived = true → ReceivedUpdate st (!u)
  entries : ∀ c ∈ s.entries, ∃ e, st.index u c = some e ∧
    UpdatedAt (D.sample st).net ((D.sample st).net.dag.past e) (!u)

theorem valid_start (D : Data Bool Ω P n) (st : State Bool Ω P) (u : Bool) :
    Valid D st u start :=
  ⟨by simp [start], by simp [start], by simp [start]⟩

variable (D : Data Bool Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem published_index {st : LiveState Ω P} {c : Nat} {entry : Entry Bool P}
    (active : Active (D.initial ω.1) (personal D ω.1) st.1.1.project)
    (reply : (D.controller.source.game.call k ω st (.update u) none).reply =
      .inl (.published c entry)) :
    let ans := D.controller.source.game.call k ω st (.update u) none
    ans.state.1.1.index u c = some ans.op := by
  obtain ⟨g, hg, ready⟩ := active.private_ready
  rcases st with ⟨⟨⟨seed, group⟩, used⟩, j⟩
  change group = some g at hg
  subst group
  let action := Action.update u (D.tape seed u g.rank)
  have legal : action.Enabled (g.tree action.author) := (ready.local_view u).shape.member u
  have ok := (g.permitted_iff action).mpr ⟨legal, by simp [action, Action.Removes]⟩
  have msg := Sum.inl.inj reply
  change (D.transition k ⟨seed, some g⟩ (.update u)).answer.reply = .published c entry at msg
  change (D.transition k ⟨seed, some g⟩ (.update u)).answer.state.index u c =
    some (D.transition k ⟨seed, some g⟩ (.update u)).answer.op
  erw [Data.transition, Data.issue, dite_eq_left ok] at msg ⊢
  have count : g.count u + 1 = c := (Reply.published.inj msg).1
  subst c
  exact g.index_publish_new action legal

theorem entry_sound (st : LiveState Ω P) (j : Nat) (r : Request Bool) {seen : Bool} {c : Nat}
    (active : Active (D.initial ω.1) (personal D ω.1) st.1.1.project)
    (known : seen = true → ReceivedPeer D st.1.1 u)
    (mem : c ∈ published u seen r
      (D.controller.source.game.call k ω st r (if r.cost = 0 then none else some (w j))).reply) :
    let nextState := (D.controller.source.game.call k ω st r
      (if r.cost = 0 then none else some (w j))).state.1.1
    ∃ e, nextState.index u c = some e ∧
      UpdatedAt (D.sample nextState).net ((D.sample nextState).net.dag.past e) (!u) := by
  cases r with
  | update x =>
    change c ∈ published u seen (.update x)
      (D.controller.source.game.call k ω st (.update x) none).reply at mem
    cases reply : (D.controller.source.game.call k ω st (.update x) none).reply with
    | inr => rw [reply] at mem; exact False.elim (Finset.notMem_empty _ mem)
    | inl z =>
      rw [reply] at mem
      cases z with
      | published d entry =>
        simp only [published] at mem
        split at mem
        · rename_i cond
          obtain ⟨rfl, rfl⟩ := cond
          obtain rfl := Finset.mem_singleton.mp mem
          let ans := D.controller.source.game.call k ω st (.update x) none
          have past : (D.sample ans.state.1.1).net.dag.past ans.op = st.1.1.inbox x :=
            sent_past D k ω st x active
          refine ⟨ans.op, published_index D k ω active reply, ?_⟩
          change UpdatedAt (D.sample ans.state.1.1).net
            ((D.sample ans.state.1.1).net.dag.past ans.op) (!x)
          rw [past]
          exact updated_later (D.call_progress k ω st (.update x) none)
            (known rfl) (inbox_sub D st.1.1 x) (Finset.Subset.refl _)
        · exact False.elim (Finset.notMem_empty _ mem)
      | _ => exact False.elim (Finset.notMem_empty _ mem)
  | _ => exact False.elim (Finset.notMem_empty _ mem)

theorem valid_next {s : Counters} (st : LiveState Ω P) (j : Nat) (r : Request Bool)
    (active : Active (D.initial ω.1) (personal D ω.1) st.1.1.project)
    (reach : D.Progress ⟨ω.1, none⟩ st.1.1) (ok : AllowOpen r)
    (valid : Valid D st.1.1 u s) :
    let ans := D.controller.source.game.call k ω st r (if r.cost = 0 then none else some (w j))
    Valid D ans.state.1.1 u (s.next u r ans.reply) := by
  let v := if r.cost = 0 then none else some (w j)
  have post := D.call_progress k ω st r v
  constructor
  · simp only [next, Bool.or_eq_true]
    exact fun h ↦ h.elim (fun was ↦ (valid.received was).progress post)
      (gotPeer_step D k ω w st j r active)
  · simp only [next, Bool.or_eq_true]
    exact fun h ↦ h.elim (fun was ↦ (valid.peerReceived was).later post)
      (step_seen D k ω w st j r reach active ok)
  · intro c mem
    rcases Finset.mem_union.mp mem with old | fresh
    · obtain ⟨e, idx, rot⟩ := valid.entries c old
      exact ⟨e, post.stable u c e idx, updated_past post (D.resolves _ idx).1 rot⟩
    · exact entry_sound D k ω w st j r active valid.received fresh

end Counters

def Audited (u : Bool) (tail : Fork.Tail P n) : Prop :=
  ∀ h, Counters.Accepts u Counters.start (tail h)

end Proofs.BeeKEM.Security.Live.Series

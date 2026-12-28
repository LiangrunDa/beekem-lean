module

public import Proofs.BeeKEM.Security.GeneralHeaderLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.HeaderLog.Matches

open Header

variable {L : Type} [DecidableEq L] {P : Suite} {m q h i : Nat}
  {g : DAG} {qs : List (Query (User m))} {v : BeeKEM.Sample (User m) P}
  {x : Draw P m q h} {hh : 0 < h} {z : Tags L m q h} {read : L → P.PK}
  (matchLog : Matches hh x v g qs z read)

include matchLog

theorem update {u : User m} {τ : Tape P}
    (hi : i ∈ v.seen) (sent : v.ops i = .update u τ)
    {t : Tree (User m) (labels L)} (perfect : t.Perfect)
    (same : tree read t = tree id (v.net.materialize (v.net.dag.past i))) :
    message read ((Action.update u (strip z (Repeated.slot q i))).send (keys L) t) =
      message id (v.net.msg i) := by
  let s := v.net.materialize (v.net.dag.past i)
  let row := Repeated.slot q i
  let σ := strip (table x) row
  obtain ⟨height, eq⟩ := matchLog.allocated.row i hi u τ sent
  have ht : t.depth = s.depth := by
    simpa only [depth] using congrArg Tree.depth same
  have actual (l : Nat) (le : l ≤ t.depth) : read ((strip z row).key l) = σ.key l := by
    have lt := le.trans_lt (ht.trans_lt height)
    simp only [σ, strip, dite_eq_left lt, matchLog.value]
  have extra (l : Nat) (lt : l < t.depth) :
      read ((strip z row).dummy (l+1)) = σ.dummy (l+1) := by
    have small := lt.trans (ht.trans_lt height)
    simp only [σ, strip, Nat.add_sub_cancel, dite_eq_left small, matchLog.value]
  have actual' (l : Nat) (le : l ≤ s.depth) : id (τ.key l) = σ.key l := by
    simp only [eq, σ, tape, strip, dite_eq_left (le.trans_lt height), id_eq, row]
  have extra' (l : Nat) (lt : l < s.depth) : id (τ.dummy (l+1)) = σ.dummy (l+1) := by
    simp only [eq, σ, tape, strip, dummyAt, Nat.add_sub_cancel, dite_eq_left (lt.trans height),
      id_eq, row]
  rw [(v.honest _ hi).2, sent, Header.update read perfect (keys L) u actual extra,
    Header.update id (materialize_fits _ _).perfect v.keys u actual' extra', same]

theorem publish (hi : i ∈ v.seen) {ms : Log L m}
    (past : ∀ j ∈ g.past i, message read (ms j) = message id (v.net.msg j)) :
    message read ((action z qs i).send (keys L)
      ((network z g qs ms).materialize (g.past i))) = message id (v.net.msg i) := by
  have same := matchLog.view ⟨_, hi⟩ past
  conv_rhs at same => rw [← matchLog.log.graph]
  rw [action, matchLog.log.event hi]
  cases act : v.ops i with
  | add a b p =>
    rw [(v.honest _ hi).2, act]
    simp only [Roster.erase, Action.send, message, matchLog.invite hi act, id_eq]
  | remove a b =>
    rw [(v.honest _ hi).2, act]
    have paths := congrArg (Tree.direct b) same
    rw [direct, direct] at paths
    exact congrArg (Message.remove (P := labels P.PK) b) paths
  | update u τ =>
    exact matchLog.update hi act (materialize_fits _ _).perfect same

theorem replayed (n : Nat) (hi : i ∈ v.seen) (le : i ≤ n) :
    message read (replay z g qs n i) = message id (v.net.msg i) := by
  induction n generalizing i with
  | zero => exact ((matchLog.log.positive _ hi).not_ge le).elim
  | succ n ih =>
    rcases lt_or_eq_of_le le with lt | rfl
    · rw [earlier _ _ _ _ lt]
      exact ih hi (Nat.le_of_lt_succ lt)
    · rw [now]
      apply matchLog.publish hi
      intro j hj
      have mem := v.closed _ hi (by rwa [matchLog.log.graph])
      exact ih mem (Nat.le_of_lt_succ (g.ranked hj))

theorem message_eq (hi : i ∈ v.seen) :
    message read (replay z g qs (q+1) i) = message id (v.net.msg i) :=
  matchLog.replayed _ hi (matchLog.allocated.bound i hi).2

theorem materialized {s : View} (present : v.seen.Nonempty) (sub : s ⊆ v.seen) :
    tree read ((network z g qs (replay z g qs (q+1))).materialize s) =
      tree id (v.net.materialize s) :=
  matchLog.view present fun _ hi ↦ matchLog.message_eq (sub hi)

end Proofs.BeeKEM.Security.Live.Wide.HeaderLog.Matches

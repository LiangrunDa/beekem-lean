module

public import Proofs.BeeKEM.Security.GeneralTimingReal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q r d e : Nat} {g : DAG} {qs front back : List (Query (User m))}
  {x : User m} {s : View} {i j l : Slot q}

def AddedLater (qs : List (Query (User m))) (x : User m) (v : View) (e : Nat) : Prop :=
  ∃ a u, u ∈ v ∧ Query.add a x u ∈ qs ∧ e < u

def AtReceiver (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View)
    (front : List (Query (User m))) (d : Nat) : Prop :=
  ∃ e ∈ s, 0 < e ∧ Query.update x e ∈ front ∧ e ∉ g.atEvent d ∧ AddedLater qs x s e

def AtSender (g : DAG) (qs : List (Query (User m))) (i j : Slot q)
    (x : User m) (e : Nat) : Prop :=
  RosterDepends g qs i j ∧ e ∈ g.past (j.val+1) ∧ AddedLater qs x (g.past (j.val+1)) e

structure OldUse (g : DAG) (qs : List (Query (User m))) (i j : Slot q)
    (x : User m) (s : View) (e : Nat) : Prop where
  path : RosterDepends g qs i j
  strict : j < i
  unasked : ¬ Asked qs (j.val+1)
  missing : e ∉ g.atEvent (j.val+1)
  received : Received g qs x s (j.val+1)

theorem RealLog.later_add {v : View} (log : RealLog g qs) (pos : 0 < e)
    (rot : Query.update x e ∈ qs)
    (notAll : ¬ ∀ u ∈ v, ∀ a, Query.add a x u ∈ qs → u < e) : AddedLater qs x v e := by
  push Not at notAll
  obtain ⟨u, mem, a, add, le⟩ := notAll
  exact ⟨a, u, mem, add, lt_of_le_of_ne le fun eq ↦
    log.different e pos a x x (eq.symm ▸ add) rot⟩

theorem RealLog.at_sender (log : RealLog g qs) (path : RosterDepends g qs i j)
    (init : RosterInitial g qs j x) (recovery : Recovery g qs x s e)
    (mem : e ∈ g.atEvent (j.val+1)) : AtSender g qs i j x e := by
  have prior := (inUse_of_initial init).before log.toActual recovery mem
  refine ⟨path, prior, log.later_add recovery.1 recovery.2.1 ?_⟩
  intro order
  obtain ⟨_, _, _, _, stale⟩ := init.1
  exact stale ⟨_, prior, recovery.1, recovery.2.1, order⟩

namespace AtLeak

variable (atLeak : AtLeak g qs x s front back r)
include atLeak

theorem at_receiver (log : RealLog g qs) (out : ¬ JoinsBefore g qs d s x) :
    AtReceiver g qs x s front d := by
  unfold JoinsBefore at out
  obtain ⟨u, outside⟩ := not_forall.mp out
  obtain ⟨mem, outside⟩ := not_imp.mp outside
  obtain ⟨rot, outside⟩ := not_imp.mp outside
  obtain ⟨missing, later⟩ := not_imp.mp outside
  have pos := log.positive x s atLeak.leak u mem
  exact ⟨u, mem, pos, (atLeak.sent_iff pos rot).mpr (atLeak.inside u mem),
    missing, log.later_add pos rot later⟩

theorem old_use (log : EntryLog g qs) (path : RosterDepends g qs i j)
    (sent : IsUpdate qs (j.val+1)) (unasked : ¬ Asked qs (j.val+1))
    (first : firstRecovery g qs x s = some e) (covered : e ∈ g.atEvent (i.val+1))
    (missing : e ∉ g.atEvent (j.val+1)) : OldUse g qs i j x s e := by
  have prior := Finset.mem_insert.mp path.in_view
  have strict : j.val+1 ∈ g.past (i.val+1) :=
    prior.resolve_left fun eq ↦ missing (eq.symm ▸ covered)
  exact ⟨path, Nat.lt_of_succ_lt_succ (g.ranked strict), unasked, missing,
    (atLeak.received_iff_missing log (log.toActual.event (Nat.succ_pos _) sent) first).mpr missing⟩

theorem pending_row_cases (log : RealLog g qs) (point : Checkpoint qs (i.val+1))
    (path : RosterDepends g qs i l) (seen : l.val+1 ∈ s)
    (up : Query.update x (l.val+1) ∈ qs) (pending : PendingRow g qs x s (l.val+1)) :
    ∃ e, Subsequent g qs x s back (i.val+1) e ∧
      ∃ j, OldUse g qs i j x s e ∧ RosterRow g qs j l := by
  obtain ⟨a, first, mem, b, used, edge, unasked, missing⟩ :=
    pending.parent log.toActual point path seen up
  obtain ⟨owner, sent, _⟩ := Direct.row_owner log.toActual edge.required up
  exact ⟨a, atLeak.subsequent point first mem, b,
    atLeak.old_use log.toEntryLog used ⟨owner, sent⟩ unasked first mem missing, edge⟩

theorem pending_initial_cases (log : RealLog g qs) (point : Checkpoint qs (i.val+1))
    (need : RosterNeeds g qs i x) (pending : PendingLeaf g qs x s) :
    (∃ d ∈ g.atEvent (i.val+1), Checkpoint qs d ∧ AtReceiver g qs x s front d) ∨
      ∃ e, Subsequent g qs x s back (i.val+1) e ∧
        ∃ j, RosterInitial g qs j x ∧
          (AtSender g qs i j x e ∨ OldUse g qs i j x s e) := by
  by_cases joins : JoinsBefore g qs (i.val+1) s x
  · obtain ⟨a, first, mem⟩ := pending _ point joins
    obtain ⟨b, path, init⟩ := need
    have future := atLeak.subsequent point first mem
    by_cases received : a ∈ g.atEvent (b.val+1)
    · exact .inr ⟨a, future, b, init, .inl
        (log.at_sender path init (firstRecovery_spec first) received)⟩
    obtain ⟨owner, sent, _⟩ := (inUse_of_initial init).2
    by_cases asked : Asked qs (b.val+1)
    · have check : Checkpoint qs (b.val+1) := ⟨asked, Nat.succ_pos _, owner, sent⟩
      refine .inl ⟨_, path.in_view, check, atLeak.at_receiver log ?_⟩
      intro order
      obtain ⟨other, same, covered⟩ := pending _ check order
      exact received (Option.some.inj (same.symm.trans first) ▸ covered)
    · exact .inr ⟨a, future, b, init, .inr
        (atLeak.old_use log.toEntryLog path ⟨owner, sent⟩ asked first mem received)⟩
  · exact .inl ⟨_, Finset.mem_insert_self .., point, atLeak.at_receiver log joins⟩

end AtLeak

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing

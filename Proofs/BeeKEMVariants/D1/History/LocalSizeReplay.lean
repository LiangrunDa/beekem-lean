module

public import Proofs.BeeKEMVariants.D1.History.LocalSizeCounter
public import Proofs.BeeKEMVariants.D1.Wire.WireHeadRange

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalSize

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady

variable {U : Type} [DecidableEq U] {w r n k c b M Q : ℕ} {a x : U}
    {p : Population U w r} {s : Ledger.State U} {X Y : Input r w}
    {qs : List (Request U)} {A α β γ : Type}

open Stage D1Wire D1Wire.Meta

abbrev Queue (M : ℕ) := List (Request (Fin M))

def reader (α β γ : Type) (queue : Queue M) : Client M α β γ (Queue M) where
  init := queue
  move
    | [] => .inl false
    | r :: _ => .inr r
  react rest _ := rest.tail

def replay (t : Trace Q M α β γ A) (root : Fin M) (queue : Queue M) :
    Trace Q M α β γ (Queue M) :=
  ⟨reader α β γ queue, root,t.k,t.π,t.t,t.ideal,t.lane⟩

theorem consumed (tr : Trace Q M α β γ (Queue M)) (queue : Queue M)
    (cli : tr.client = reader α β γ queue) (le : n ≤ Q) :
    let localQueue := (tr.step n).value.app.localState
    requests tr n ++ localQueue = queue ∧ localQueue = queue.drop n := by
  induction n with
  | zero =>
    rw [tr.start,requests]
    simp only [startApp,cli,reader,List.nil_append,List.drop_zero,and_self]
  | succ n ih =>
    have prev := ih (by omega)
    let q : Fin Q := ⟨n,le⟩
    have same : (tr.app q).localState = (tr.step n).value.app.localState := (tr.same q).2.1
    have step : (tr.step (n+1)).value.app.localState =
        (tr.step n).value.app.localState.tail := by
      change (tr.step (q.val+1)).value.app.localState = _
      rw [tr.last q]
      dsimp only [settled,conclude,command]
      rw [cli,same]
      cases (tr.step n).value.app.localState <;> rfl
    dsimp only
    rw [step,requests,dite_eq_left (show n < Q from le)]
    constructor
    · rw [Trace.cmd,command,cli,same]
      rw [List.append_assoc,← prev.1]
      cases (tr.step n).value.app.localState <;> rfl
    rw [prev.2,← List.drop_one,List.drop_drop]

theorem replay_prefix (t : Trace Q M α β γ A) (root : Fin M) (queue : Queue M) (le : n ≤ Q) :
    requests (replay t root queue) n = queue.take n := by
  obtain ⟨eq,drop⟩ := consumed (replay t root queue) queue rfl le
  rw [drop] at eq
  exact List.append_cancel_right (eq.trans (List.take_append_drop n queue).symm)

theorem replay_all (t : Trace Q M α β γ A) (root : Fin M) (queue : Queue M) (len : queue.length ≤ Q) :
    requests (replay t root queue) Q = queue := by
  rw [replay_prefix _ _ _ le_rfl,List.take_of_length_le len]

variable {p' : Population (Fin M) w r} (d : Schedule p')
    (t : Trace (rounds w r) M α β γ A)

def play (X Y : Input r w) := replay t p'.root (d.requests X Y)

theorem play_run (X Y : Input r w) (le : n ≤ rounds w r) :
    ((play d t X Y).base n).state = execute p' ((d.requests X Y).take n) := by
  rw [← requests_run _ _ le,play,replay_prefix _ _ _ le]
  rfl

theorem play_finish (X Y : Input r w) :
    ((play d t X Y).base (rounds w r)).state = execute p' (d.requests X Y) := by
  rw [play_run _ _ _ _ le_rfl,List.take_of_length_le (uniform d X Y)]

theorem play_small (X Y : Input r w) (le : n ≤ rounds w r) :
    Small ((play d t X Y).base n).state.hist := by
  rw [play_run _ _ _ _ le]
  exact d.prefix_small X Y (List.take_prefix ..)

end BeeKEMVariants.Dynamic.D1LocalSize

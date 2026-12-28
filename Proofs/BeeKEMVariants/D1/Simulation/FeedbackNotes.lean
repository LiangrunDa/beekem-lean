module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackPublish

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Send
noncomputable section
open Stage D1Wire Head.LocalName
variable {α β γ : Type} {q : Fin Q} {i : ℕ} {y : Fin (M+1)} {rs : List Head.Link}
    {r : Request (Fin (M+1))} (tr : Trace Q (M+1) α β γ A)

def received (q : Fin Q) (y : Fin (M+1)) (i : ℕ) :=
  (tr.idx q).plan (tr.cmd q) = .receive y i

def Issued (q : Fin Q) (y : Fin (M+1)) (rs : List Head.Link) :=
  (Meta.afterStation tr q y).files = Meta.issued tr q y rs :: (Meta.station tr q y).files

theorem receive_touch (cmd : tr.cmd q = .inr r) (got : received tr q y i) :
    Head.Trace.touch (tr.idx q).state r y = some i := by
  rw [received,cmd,Stage.Index.plan] at got
  simp only [Head.Trace.touch,got,↓reduceIte]

theorem body (cmd : tr.cmd q = .inr r) (got : received tr q y i) (sent : Issued tr q y rs) :
    ((Meta.station tr q y).prepare (Ledger.step (tr.idx q).state r).hist
      ((tr.idx q).state.hist.inbox y) i).top.z = rs := by
  rw [Issued,Meta.step_station tr cmd,Head.Trace.advance,receive_touch tr cmd got] at sent
  dsimp only [Head.State.next,Head.State.compact] at sent
  split at sent
  · have contra := congrArg List.length sent
    simp only [Head.State.prepare,List.length_cons] at contra
    omega
  exact congrArg Head.Note.body (List.cons.inj sent).1

theorem born_eq (got : received tr q y i) (prev : Word) :
    born (page tr q.val prev) (postPage tr q) =
      decide ((Meta.station tr q y).files.length < (Meta.afterStation tr q y).files.length) := by
  have who : D1Logic.uid (Core.decision (postPage tr q)) = y.val := by
    unfold received at got
    rw [dec,got,← D1Logic.decision_eq,D1Logic.decision,D1Logic.uid_mark]
  simp only [born,who]
  simp only [postPage,here_eq,Local.serial_eq]
  rfl

theorem pending (cmd : tr.cmd q = .inr r) (got : received tr q y i)
    (sent : Issued tr q y rs) (prev : Word) :
    Local.pending (M+1) (here (page tr q.val prev) y.val)
      (Signal.message (M+1) Q (left (Core.ledger (page tr q.val prev)))
        (left (Core.ledger (postPage tr q))) (Core.decision (postPage tr q)) y.val) =
      (Head.LocalName.links (address (Meta.afterState tr q)) rs).map Local.ref := by
  have h := Flat.room (tr.sound (q.val+1) q.isLt)
  rw [Sites.post tr cmd] at h
  have eq : left (Core.ledger (postPage tr q)) = Core.recorded Q (tr.base (q.val+1)).state :=
    led tr _ _
  rw [eq,led,← tr.old,dec,cmd,Stage.Index.plan,here_eq,Sites.stable,Meta.afterState,
    Sites.post tr cmd,Signal.message_eq (receive_touch tr cmd got) h.le,
    Local.pending_eq,Hot.pending_eq,body tr cmd got sent]

theorem note_eq (cmd : tr.cmd q = .inr r) (got : received tr q y i)
    (sent : Issued tr q y rs) (prev : Word) (group : Word) :
    note (M+1) Q (page tr q.val prev) (postPage tr q) =
      (Meta.fields tr.anchor).put
        (Meta.attach (tr.idx q).state (Meta.issued tr q y rs) group []).info := by
  have who : D1Logic.uid (Core.decision (postPage tr q)) = y.val := by
    unfold received at got
    rw [dec,got,← D1Logic.decision_eq,D1Logic.decision,D1Logic.uid_mark]
  have mem : Meta.issued tr q y rs ∈ (Meta.afterStation tr q y).files := by
    unfold Issued at sent
    rw [sent]
    exact List.mem_cons_self
  rw [← Meta.received_stable tr got mem]
  simp only [note,who]
  rw [pending tr cmd got sent,here_eq,Local.serial_eq]
  let h : Header (Fin (M+1)) := ⟨(y,(Meta.station tr q y).files.length),
    Head.LocalName.links (address (Meta.afterState tr q)) rs⟩
  exact congrArg (· ++ [0]) (Serial.heads_eq tr.anchor h)

variable (g : Labels) (z : ℕ) (seed : Word)

def auxTag (q : Fin Q) (p : Head.Note (Fin (M+1)) Unit) :=
  Frame.tag g z seed q.val tr.anchor (Meta.attach (tr.idx q).state p (g.group z) []).info []

def letter (q : Fin Q) (p : Head.Note (Fin (M+1)) Unit) :=
  Meta.attach (tr.idx q).state p (g.group z) (auxTag tr g z seed q p)

theorem attach (cmd : tr.cmd q = .inr r) (got : received tr q y i)
    (sent : Issued tr q y rs) (p : ℕ) (prev reply : Word) :
    tell g (M+1) Q z p seed (page tr q.val prev) (postPage tr q) reply =
      Meta.encode tr.anchor (letter tr g z seed q (Meta.issued tr q y rs)) := by
  have kind : D1Logic.kind (Core.decision (postPage tr q)) = 3 := by
    unfold received at got
    rw [dec,got,← D1Logic.decision_eq,D1Logic.decision,D1Logic.kind_mark]
  have yes : born (page tr q.val prev) (postPage tr q) = true := by
    unfold Issued at sent
    rw [born_eq tr got,sent,List.length_cons]
    exact decide_eq_true (Nat.lt_succ_self _)
  simp only [tell,kind,yes,show (3:ℕ) ≠ 2 by decide,↓reduceIte,decide_true,Bool.true_and,counter]
  rw [note_eq tr cmd got sent prev (g.group z),Frame.write_eq]
  rfl

theorem no_attach (got : received tr q y i)
    (same : (Meta.afterStation tr q y).files = (Meta.station tr q y).files)
    (p : ℕ) (prev reply : Word) :
    tell g (M+1) Q z p seed (page tr q.val prev) (postPage tr q) reply = [] := by
  have kind : D1Logic.kind (Core.decision (postPage tr q)) = 3 := by
    unfold received at got
    rw [dec,got,← D1Logic.decision_eq,D1Logic.decision,D1Logic.kind_mark]
  simp only [tell,kind,born_eq tr got,same,lt_self_iff_false,decide_false,Bool.and_false,
    show (3:ℕ) ≠ 2 by decide,↓reduceIte,Bool.false_eq_true]

theorem quiet (unposted : ∀ a, ¬tr.Posted q a)
    (unreceived : ∀ y i, ¬received tr q y i) (p : ℕ) (prev reply : Word) :
    tell g (M+1) Q z p seed (page tr q.val prev) (postPage tr q) reply = [] := by
  unfold tell
  rw [dec,← D1Logic.decision_eq]
  cases d : (tr.idx q).plan (tr.cmd q) with
  | publish a => exact (unposted a (Stage.Index.event_iff.mpr d)).elim
  | receive y i => exact (unreceived y i d).elim
  | ask b i => cases b <;> rfl
  | _ => rfl

end
end Send

end BeeKEMVariants.Dynamic.Feedback

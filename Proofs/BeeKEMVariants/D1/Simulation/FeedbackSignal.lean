module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackCounts

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Signal

open Head.LocalName

def bit (b : Bool) : Word := [b]

def clear (v past : Word) := (viewRead v).all fun j ↦ inView past j

def active (Q : ℕ) (w v : Word) (x : ℕ) :=
  D1Logic.active Q w v x && decide (Counts.counted w v 3 x = 0)

def mark (M : ℕ) (w v old : Word) :=
  tab M fun x ↦ bit (Counts.drop w v old x)

def code (a : Hot.Signal (Fin M)) :=
  pair (Counts.name a.id) (pair (bit a.clear) (pair (bit a.eligible)
    (arr fun x : Fin M ↦ bit (decide (x ∈ a.drops)))))

def read (M Q : ℕ) (w v old : Word) (i : ℕ) :=
  pair (Counts.address w i) (pair (bit (clear old (D1Logic.past w i)))
    (pair (bit (active Q w v (D1Logic.uid (D1Logic.msg w i)))) (mark M w v old)))

def hit (d : Word) (y : ℕ) :=
  (decide (D1Logic.kind d = 2) && decide (y = D1Logic.uid (right d))) ||
  (decide (D1Logic.kind d = 3) && decide (y = D1Logic.uid d))

def message (M Q : ℕ) (old new d : Word) (y : ℕ) :=
  read M Q new (D1Logic.box new y) (D1Logic.box old y) (D1Logic.number old d)

theorem clear_eq (v past : View) : clear (viewCode v) (viewCode past) = decide (v ⊆ past) := by
  apply Bool.eq_iff_iff.mpr
  simp only [clear,viewRead_value,List.all_eq_true,Finset.mem_sort,inView_value,
    decide_eq_true_eq]
  exact ⟨fun h _ hi ↦ h _ hi,fun h _ hi ↦ h hi⟩

variable {i : ℕ} {st : Ledger.State (Fin M)} {v old : View} {r : Request (Fin M)}
    {y : Fin M}

theorem active_eq (st : Ledger.State (Fin M)) (x : Fin M) (bound : D1Logic.Small Q v) :
    active Q (Core.recorded Q st) (viewCode v) x.val = decide (Head.Eligible st.hist v x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [active,Core.recorded,Bool.and_eq_true,D1Logic.active_iff _ _ _ bound,
    Counts.removed _ _ _ bound,decide_eq_true_eq,Finset.card_eq_zero,Head.eligible_iff]

theorem mark_eq (st : Ledger.State (Fin M)) (old : View) (bound : D1Logic.Small Q v) :
    mark M (Core.recorded Q st) (viewCode v) (viewCode old) =
      arr (fun x : Fin M ↦ bit (decide (x ∈ Head.targets st.hist (v \ old)))) := by
  apply tab_eq
  intro x
  exact congrArg bit (Bool.eq_iff_iff.mpr ((Counts.drop_value _ _ _ bound _).trans
    decide_eq_true_iff.symm))

theorem read_eq (st : Ledger.State (Fin M)) (old : View) (hi : i < Q+2)
    (bound : D1Logic.Small Q (Head.joined st.hist old i)) :
    read M Q (Core.recorded Q st) (viewCode (Head.joined st.hist old i)) (viewCode old) i =
      code (Hot.signal (Head.LocalName.address st) st.hist old i) := by
  rw [read,Counts.address_value st hi,mark_eq st old bound]
  have ps : D1Logic.past (Core.recorded Q st) i = viewCode (st.hist.dag.past i) :=
    D1Logic.past_code _ _ hi
  have msg : D1Logic.msg (Core.recorded Q st) i = D1Logic.ev (st.hist.event i) :=
    D1Logic.msg_code _ _ hi
  rw [ps,msg,clear_eq,D1Logic.uid_ev,active_eq st _ bound]
  rfl

theorem hit_eq (st : Ledger.State (Fin M)) (r : Request (Fin M)) (y : Fin M) :
    hit (D1Port.decisionCode (Ledger.plan st r)) y.val = (Head.Trace.touch st r y).isSome := by
  rw [← D1Logic.decision_eq,Head.Trace.touch]
  have tag (h : Prop) [Decidable h] (i : ℕ) : (if h then some i else none).isSome = decide h := by
    split <;> simp_all
  cases Ledger.plan st r with
  | ask b j => cases b <;> simp [hit,D1Logic.decision]
  | _ =>
    simp [hit,D1Logic.decision,D1Logic.deny,D1Logic.uid_ev,
      show ∀ w, right (D1Logic.post w) = w from fun w ↦ right_pair _ _,Fin.val_inj,tag]

theorem number_eq (touch : Head.Trace.touch st r y = some i) (Q : ℕ) :
    D1Logic.number (Core.recorded Q st) (D1Port.decisionCode (Ledger.plan st r)) = i := by
  rw [← D1Logic.decision_eq,Core.recorded]
  rw [Head.Trace.touch] at touch
  cases e : Ledger.plan st r <;> simp [e] at touch
  · simp [D1Logic.number,D1Logic.decision,D1Logic.rank_code,touch.2]
  · simp [D1Logic.number,D1Logic.decision,touch.2]

theorem message_eq (touch : Head.Trace.touch st r y = some i)
    (bound : (Ledger.step st r).hist.rank ≤ Q+2) :
    message M Q (Core.recorded Q st) (Core.recorded Q (Ledger.step st r))
      (D1Port.decisionCode (Ledger.plan st r)) y.val =
    code (Hot.signal (Head.LocalName.address (Ledger.step st r))
      (Ledger.step st r).hist (st.hist.inbox y) i) := by
  obtain ⟨known,_,inbox,_⟩ := Head.Trace.touched touch
  have hi := D1Logic.Small.view bound i known
  have room := D1Logic.Small.box y bound
  rw [inbox] at room
  rw [message,number_eq touch]
  simp only [Core.recorded,D1Logic.box_code,inbox]
  exact read_eq _ _ hi room

section Time
variable {X : Type} {e : X ↪ Word} {m q i : X → ℕ} {w v u : X → Word} {b : X → Bool}

@[fun_prop] theorem bit_time (hb : ComputableInPolyTime b e encBool) :
    ComputableInPolyTime (fun x ↦ bit (b x)) e encBits :=
  hb.of_enc_eq (fun _ ↦ rfl)

@[fun_prop] theorem clear_time (hv : ComputableInPolyTime v e encBits)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ clear (v x) (u x)) e encBool :=
  allWith (inView_time (hu.comp (ComputableInPolyTime.fst e encUnary))
    (ComputableInPolyTime.snd e encUnary)) id' (viewRead_time hv)

@[fun_prop] theorem active_time (hq : ComputableInPolyTime q e encUnary)
    (hw : ComputableInPolyTime w e encBits) (hv : ComputableInPolyTime v e encBits)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x ↦ active (q x) (w x) (v x) (i x)) e encBool := by
  unfold active
  fun_prop

@[fun_prop] theorem mark_time (hm : ComputableInPolyTime m e encUnary)
    (hw : ComputableInPolyTime w e encBits) (hv : ComputableInPolyTime v e encBits)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ mark (m x) (w x) (v x) (u x)) e encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have j := ComputableInPolyTime.snd e encUnary
  exact tab_time hm (bit_time (Counts.drop_time (hw.comp p) (hv.comp p) (hu.comp p) j))

@[fun_prop] theorem read_time (hm : ComputableInPolyTime m e encUnary)
    (hq : ComputableInPolyTime q e encUnary) (hw : ComputableInPolyTime w e encBits)
    (hv : ComputableInPolyTime v e encBits) (hu : ComputableInPolyTime u e encBits)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x ↦ read (m x) (q x) (w x) (v x) (u x) (i x)) e encBits := by
  unfold read
  fun_prop

@[fun_prop] theorem hit_time (hw : ComputableInPolyTime w e encBits)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x ↦ hit (w x) (i x)) e encBool := by
  unfold hit
  fun_prop

@[fun_prop] theorem message_time (hm : ComputableInPolyTime m e encUnary)
    (hq : ComputableInPolyTime q e encUnary) (hw : ComputableInPolyTime w e encBits)
    (hv : ComputableInPolyTime v e encBits) (hu : ComputableInPolyTime u e encBits)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x ↦ message (m x) (q x) (w x) (v x) (u x) (i x)) e encBits := by
  unfold message
  fun_prop

end Time
end Signal

end BeeKEMVariants.Dynamic.Feedback

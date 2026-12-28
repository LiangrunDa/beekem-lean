module

public import Proofs.BeeKEMVariants.D1.Protocol.Ledger
public import Proofs.BeeKEM.PPT.Frontier.Delivery
public import Proofs.BeeKEM.PPT.Frontier.InspectBatches
public import Proofs.BeeKEM.PPT.Frontier.InspectPass

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Logic

open Security Security.Live Security.Live.Wide
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {M Q i j : Nat}
    {g : History (Fin M)} {o : Option (Fin M)} {v : View} {x a : Fin M}

def mark (k a x : Nat) : Word := pair (unaryWord k) (pair (unaryWord a) (unaryWord x))

def ev : Event (Fin M) → Word
  | .grant a x => mark 0 a.val x.val
  | .join x => mark 1 x.val x.val
  | .update x => mark 2 x.val x.val
  | .remove a x => mark 3 a.val x.val

def kind (w : Word) := (left w).length
def uid (w : Word) := (left (right w)).length
def arg (w : Word) := (right (right w)).length
def action (w : Word) (k x : Nat) := decide (kind w = k) && decide (x = arg w)
def rotate (w : Word) := decide (kind w = 1) || decide (kind w = 2)

def idWord (x : Fin M) : Word := unaryWord x.val
def table (Q : Nat) (g : History (Fin M)) : Word := tab (Q+2) fun i ↦ ev (g.event i)
def senders (Q : Nat) (g : History (Fin M)) : Word :=
  tab (Q+2) fun i ↦ idWord (g.event i).author
def boxes (g : History (Fin M)) : Word := arr fun x ↦ viewCode (g.inbox x)

def code (Q : Nat) (o : Option (Fin M)) (g : History (Fin M)) : Word :=
  ledger (o.elim 0 Fin.val) (maybeCode idWord o) g.rank (viewCode g.seen)
    (dagCode Q g.dag) (senders Q g) (table Q g) (boxes g)

def online (g : Word) := hasEvent (originKey g)
def msg (g : Word) (i : Nat) := get (messages g) i
def box (g : Word) (x : Nat) := get (inboxes g) x
def past (g : Word) (i : Nat) := get (edges g) i
def slice (Q : Nat) (g : Word) (i : Nat) := enterId Q (past g i) i

@[simp] theorem kind_mark (k a x : Nat) : kind (mark k a x) = k := by
  rw [kind, mark, left_pair, unaryWord_length]
@[simp] theorem uid_mark (k a x : Nat) : uid (mark k a x) = a := by
  rw [uid, mark, right_pair, left_pair, unaryWord_length]
@[simp] theorem arg_mark (k a x : Nat) : arg (mark k a x) = x := by
  rw [arg, mark, right_pair, right_pair, unaryWord_length]

theorem uid_ev (e : Event (Fin M)) : uid (ev e) = e.author.val := by
  cases e <;> simp [ev, Event.author]
theorem structural_ev (e : Event (Fin M)) : (!decide (kind (ev e) = 0)) = e.structural := by
  cases e <;> simp [ev, Event.structural]
theorem invite_ev (e : Event (Fin M)) (x : Fin M) :
    action (ev e) 0 x.val = Policy.invited x e := by
  cases e <;> simp [ev, action, Policy.invited, Fin.val_inj]
theorem join_ev (e : Event (Fin M)) (x : Fin M) :
    action (ev e) 1 x.val = Policy.joined x e := by
  cases e <;> simp [ev, action, Policy.joined, Fin.val_inj]
theorem remove_ev (e : Event (Fin M)) (x : Fin M) :
    action (ev e) 3 x.val = Policy.removed x e := by
  cases e <;> simp [ev, action, Policy.removed, Fin.val_inj]
theorem rotate_ev (e : Event (Fin M)) : rotate (ev e) = e.row.isSome := by
  cases e <;> simp [ev, rotate, Event.row]
theorem row_ev (e : Event (Fin M)) (x : Fin M) :
    (rotate (ev e) && decide (uid (ev e) = x.val)) = true ↔ e.row = some x := by
  rw [rotate_ev, uid_ev]
  cases e <;> simp [Event.author, Event.row, Fin.val_inj]

section Projections
variable (Q : Nat) (o : Option (Fin M)) (g : History (Fin M))

theorem founder_code : founder (code Q o g) = o.elim 0 Fin.val := by
  simp only [founder, code, ledger, left_pair, unaryWord_length]
theorem origin_code : originKey (code Q o g) = maybeCode idWord o := by
  simp only [originKey, code, ledger, left_pair, right_pair]
theorem online_code : online (code Q o g) = o.isSome := by
  rw [online, origin_code]
  cases o <;> simp only [hasEvent, maybeCode, present, absent, left_pair] <;> rfl
theorem rank_code : eventId (code Q o g) = g.rank := by
  simp only [eventId, code, ledger, left_pair, right_pair, unaryWord_length]
theorem seen_code : seenIds (code Q o g) = viewCode g.seen := by
  simp only [seenIds, code, ledger, left_pair, right_pair]
theorem edges_code : edges (code Q o g) = dagCode Q g.dag := by
  simp only [edges, code, ledger, left_pair, right_pair]
theorem senders_code : authors (code Q o g) = senders Q g := by
  simp only [authors, code, ledger, left_pair, right_pair]
theorem table_code : messages (code Q o g) = table Q g := by
  simp only [messages, code, ledger, left_pair, right_pair]
theorem boxes_code : inboxes (code Q o g) = boxes g := by
  simp only [inboxes, code, ledger, right_pair]
theorem box_code (x : Fin M) : box (code Q o g) x.val = viewCode (g.inbox x) := by
  rw [box, boxes_code, boxes, get_arr]
end Projections

def Small (Q : Nat) (v : View) := ∀ i ∈ v, i < Q+2

theorem Small.mono {s : View} (h : Small Q v) (sub : s ⊆ v) : Small Q s :=
  fun i hi ↦ h i (sub hi)

theorem Small.view (h : g.rank ≤ Q+2) : Small Q g.seen :=
  fun _ hi ↦ (g.before hi).trans_le h

theorem Small.box (x : Fin M) (h : g.rank ≤ Q+2) : Small Q (g.inbox x) :=
  (Small.view h).mono (g.sub x)

theorem Small.past (d : DAG) (hi : i < Q+2) : Small Q (d.past i) :=
  fun _ hj ↦ (d.ranked hj).trans hi

theorem Small.slice (d : DAG) (hi : i < Q+2) : Small Q (d.atEvent i) := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | h
  · exact hi
  · exact (d.ranked h).trans hi

theorem msg_code (o : Option (Fin M)) (g : History (Fin M)) (hi : i < Q+2) :
    msg (code Q o g) i = ev (g.event i) := by
  rw [msg, table_code, table, get_tab hi]

theorem past_code (o : Option (Fin M)) (g : History (Fin M)) (hi : i < Q+2) :
    past (code Q o g) i = viewCode (g.dag.past i) := by
  rw [past, edges_code, get_dagCode_of_lt g.dag hi]

theorem slice_code (o : Option (Fin M)) (g : History (Fin M)) (hi : i < Q+2) :
    slice Q (code Q o g) i = viewCode (g.dag.atEvent i) := by
  rw [slice, past_code o g hi, enterId_value hi (Small.past g.dag hi)]
  rfl

theorem sent_code (o : Option (Fin M)) (x : Fin M) (bound : g.rank ≤ Q+2) :
    sentIds (code Q o g) x.val = g.sent x := by
  rw [sentIds, seen_code, viewRead_value, History.sent, History.sentOf, sent_order]
  apply filter_sorted_view
  intro i
  simp only [History.authoredOf, Finset.mem_filter, decide_eq_true_eq]
  apply and_congr_right
  intro hi
  rw [senders_code, senders, get_tab (Small.view bound i hi), idWord, unaryWord_length, Fin.val_inj]

theorem count_code (a x : Fin M) (bound : g.rank ≤ Q+2) :
    userCount (code Q (some a) g) x.val = g.count a x := by
  rw [userCount, sent_code _ x bound, initialCount, founder_code, History.count_eq,
    History.base]
  simp [Option.elim, Fin.val_inj]

theorem index_code (a x : Fin M) (bound : g.rank ≤ Q+2) (c : Nat) :
    findEvent (code Q (some a) g) x.val (encNat c) = maybeCode unaryWord (g.index a x c) := by
  rw [findEvent, sent_code _ x bound, initialCount, founder_code, eventAt_value, History.index_eq,
    History.base]
  simp [Option.elim, Fin.val_inj]

@[fun_prop] theorem mark_time {k : A → Nat} {a : A → Nat} {x : A → Nat}
    (hk : ComputableInPolyTime k enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ mark (k z) (a z) (x z)) enc encBits := by
  unfold mark
  fun_prop

@[fun_prop] theorem kind_time {w : A → Word}
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun z ↦ kind (w z)) enc encUnary := by
  unfold kind
  fun_prop

@[fun_prop] theorem uid_time {w : A → Word}
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun z ↦ uid (w z)) enc encUnary := by
  unfold uid
  fun_prop

@[fun_prop] theorem arg_time {w : A → Word}
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun z ↦ arg (w z)) enc encUnary := by
  unfold arg
  fun_prop

@[fun_prop] theorem action_time {w : A → Word} {k : A → Nat} {x : A → Nat}
    (hw : ComputableInPolyTime w enc encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ action (w z) (k z) (x z)) enc encBool := by
  unfold action
  fun_prop

@[fun_prop] theorem rotate_time {w : A → Word}
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun z ↦ rotate (w z)) enc encBool := by
  unfold rotate
  fun_prop

@[fun_prop] theorem online_time {g : A → Word}
    (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun z ↦ online (g z)) enc encBool := by
  unfold online
  fun_prop

@[fun_prop] theorem msg_time {g : A → Word} {i : A → Nat}
    (hg : ComputableInPolyTime g enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z ↦ msg (g z) (i z)) enc encBits := by
  unfold msg
  fun_prop

@[fun_prop] theorem box_time {g : A → Word} {i : A → Nat}
    (hg : ComputableInPolyTime g enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z ↦ box (g z) (i z)) enc encBits := by
  unfold box
  fun_prop

@[fun_prop] theorem past_time {g : A → Word} {i : A → Nat}
    (hg : ComputableInPolyTime g enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z ↦ past (g z) (i z)) enc encBits := by
  unfold past
  fun_prop

@[fun_prop] theorem slice_time {q : A → Nat} {g : A → Word} {i : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (hg : ComputableInPolyTime g enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z ↦ slice (q z) (g z) (i z)) enc encBits := by
  unfold slice
  fun_prop

end Proofs.BeeKEM.Variants.C1.D1Logic

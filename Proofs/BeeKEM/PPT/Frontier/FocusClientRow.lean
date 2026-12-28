module

public import Proofs.BeeKEM.PPT.Frontier.FocusClientSeed

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Phase.Private Phase.Private.Window
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)
open TreeStack (size_pair size_unary)
open ClientView (ctr)
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

variable {V : Suite}

def rowCode (Q : Nat) (g : Phase.Meter.Row (User M)) : Word :=
  ledger g.creator.val [] (nextId g.seen) (viewCode g.seen)
    (tab (Q+2) fun i ↦ viewCode (g.past i))
    (arr fun x ↦ encList encUnary (g.sent x)) [] (arr fun x ↦ viewCode (g.inbox x))

def encodeRow (Q : Nat) (g : Public.Group (User M) V) := rowCode Q (Phase.Meter.row g)

def cache (Q : Nat) (c : Phase.Meter.Cache (User M) V) := maybeCode (rowCode Q) c.data

theorem cache_store (Q : Nat) (g : Phase.Seen (User M) V) :
    cache Q (Phase.Meter.store g) = maybeCode (encodeRow Q) g := by
  cases g <;> rfl

def fresh (M Q x : Nat) : Word :=
  ledger x [] 1 (viewCode ∅) (repeatTab (Q+2) (viewCode ∅))
    (repeatTab (M+1) []) [] (repeatTab (M+1) (viewCode ∅))

def push (xs : Word) (j : Nat) : Word := xs ++ encList encUnary [j]

def post (M Q : Nat) (g : Word) (u : Nat) : Word :=
  let i := eventId g
  let v := get (inboxes g) u
  ledger (founder g) [] (i+1) (enterId Q (seenIds g) i)
    (moreEdges Q (edges g) (seenIds g) i v)
    (writeTab (M+1) (authors g) u (push (get (authors g) u) i)) []
    (writeTab (M+1) (inboxes g) u (enterId Q v i))

section

variable {m q i u : A → Nat} {g : A → Word}

@[fun_prop] theorem fresh_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun a ↦ fresh (m a) (q a) (u a)) enc encBits := by
  unfold fresh
  fun_prop

@[fun_prop] theorem push_time (hg : ComputableInPolyTime g enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ push (g a) (i a)) enc encBits :=
  bitsAppend hg (((ComputableInPolyTime.cons encUnary).comp
    (hi.prod (.const []))).of_enc_eq fun _ ↦ rfl)

@[fun_prop] theorem post_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hg : ComputableInPolyTime g enc encBits)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun a ↦ post (m a) (q a) (g a) (u a)) enc encBits := by
  unfold post
  fun_prop

end

variable (Q : Nat) (g : Public.Group (User M) V)

theorem founder_row : founder (encodeRow Q g) = g.net.creator.val := by
  simp only [encodeRow, rowCode, Phase.Meter.row, founder, ledger, left_pair, unaryWord_length]

theorem id_row : eventId (encodeRow Q g) = g.rank := by
  simp only [encodeRow, rowCode, Phase.Meter.row, eventId, ledger, left_pair, right_pair,
    unaryWord_length, Public.Group.rank]

theorem seen_row : seenIds (encodeRow Q g) = viewCode g.seen := by
  simp only [encodeRow, rowCode, Phase.Meter.row, seenIds, ledger, left_pair, right_pair]

theorem dag_row : edges (encodeRow Q g) = dagCode Q g.net.dag := by
  simp only [encodeRow, rowCode, Phase.Meter.row, edges, ledger, left_pair, right_pair, dagCode]

theorem sent_row : authors (encodeRow Q g) = arr fun x ↦ encList encUnary (g.sent x) := by
  simp only [encodeRow, rowCode, Phase.Meter.row, authors, ledger, left_pair, right_pair]

theorem inbox_row : inboxes (encodeRow Q g) = inboxCode g := by
  simp only [encodeRow, rowCode, Phase.Meter.row, inboxes, ledger, right_pair, inboxCode]

theorem pk_row : originKey (encodeRow Q g) = [] := by
  simp only [encodeRow, rowCode, originKey, ledger, left_pair, right_pair]

theorem msg_row : messages (encodeRow Q g) = [] := by
  simp only [encodeRow, rowCode, messages, ledger, left_pair, right_pair]

theorem fresh_value (x : User M) (pk : V.PK) :
    fresh M Q x.val = encodeRow Q (Public.Group.create x pk) := by
  rw [encodeRow, ← Phase.Meter.fresh_eq]
  unfold fresh rowCode Phase.Meter.fresh
  congr 1 <;> exact tab_eq fun _ ↦ rfl

theorem receive_value (x : User M) {i : Nat} (hi : i ∈ g.seen) (le : g.rank ≤ Q+2) :
    receiveMsg M Q (encodeRow Q g) x.val i = encodeRow Q (g.receive x i hi) := by
  simp only [receiveMsg, founder_row, pk_row, id_row, seen_row, dag_row, sent_row, msg_row,
    inbox_row, inboxCode, get_arr,
    combineSeen_value g.net.dag (seen_bound Q g le i hi) (inbox_bound Q g le x)]
  unfold encodeRow rowCode
  congr 1
  unfold writeTab
  apply tab_eq
  intro y
  simp only [get_arr, Fin.val_inj]
  change _ = viewCode (g.merge x i y)
  by_cases h : y = x
  · subst y
    simp [Public.Group.merge]
  simp [Public.Group.merge,h]

theorem post_value (u : User M) (msg : Message (User M) V) (lt : g.rank < Q+2) :
    post M Q (encodeRow Q g) u.val = encodeRow Q (g.publish u msg) := by
  simp only [post, founder_row, id_row, seen_row, dag_row, sent_row, inbox_row, inboxCode,
    get_arr, enterId_value lt (seen_bound Q g lt.le), enterId_value lt (inbox_bound Q g lt.le u)]
  unfold encodeRow rowCode
  congr 1
  · exact (nextId_insert g.seen).symm
  · apply eq_tab
    intro i hi
    simp only [get_dagCode_of_lt g.net.dag hi, inView_value, Phase.Meter.row, Public.Group.publish,
      Public.Group.network, grow, parents, Public.Group.rank, decide_eq_true_eq]
    split_ifs <;> rfl
  · unfold writeTab
    apply tab_eq
    intro x
    simp only [get_arr, Fin.val_inj, Phase.Meter.row, Cost.Path.Scope.sent_publish]
    by_cases h : x = u
    · subst x
      simp only [ite_true, push, encList_append]
    simp only [ite_eq_right h]
  · unfold writeTab
    apply tab_eq
    intro x
    simp only [get_arr, Fin.val_inj, Phase.Meter.row]
    by_cases h : x = u
    · subst x
      simp [Public.Group.publish, Public.Group.advance]
    simp [Public.Group.publish, Public.Group.advance,h]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient

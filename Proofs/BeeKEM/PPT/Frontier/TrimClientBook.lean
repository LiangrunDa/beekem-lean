module

public import Proofs.BeeKEM.PPT.Frontier.NestedFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.TrimClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement Levels.Family ClientView
open Inspect (qTag qWho qTarget qSeen)
open TreeStack (size_pair size_unary)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i z : Nat} {A : Type} {enc : A ↪ Word}

def keep (d : Nat) (held : Word) : Word :=
  encList encBits ((list held).take d)

def restore (fill : Word) (k : Nat) (keys held : Word) : Word :=
  let front := (list held).take k
  let tail := (list keys).drop front.length
  encList encBits front ++ padArchive fill (encList encBits tail)

def rebuild (fill : Word) (k : Nat) (hello inner : Word) (x : Nat) (held : Word) : Word :=
  if qTag hello = 0 then restore fill k (archivedKeys (right hello) k inner x) held
  else held

def wallet (s : Word) := right (right (right (right s)))

def replace (s held : Word) :=
  pair (left s) (pair (left (right s)) (pair (left (right (right s)))
    (pair (left (right (right (right s)))) held)))

def edit (fill : Word) (k : Nat) (hello inner : Word) (x d : Nat) (y : Word) :=
  if qTag y = 5 then
    let s := right y
    labelWord 5 (replace s (rebuild fill k hello inner x (keep d (wallet s))))
  else y

section

variable {fill keys held hello inner s y : A → Word} {d k x : A → Nat}

@[fun_prop] theorem keep_time (hd : ComputableInPolyTime d enc encUnary)
    (hw : ComputableInPolyTime held enc encBits) :
    ComputableInPolyTime (fun a ↦ keep (d a) (held a)) enc encBits :=
  (listTakeWithInput ((Decoder.list Decoder.bits).computableInPolyTime.comp hw) hd).of_enc_eq
    fun _ ↦ rfl

@[fun_prop] theorem restore_time (hf : ComputableInPolyTime fill enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime keys enc encBits)
    (hw : ComputableInPolyTime held enc encBits) :
    ComputableInPolyTime (fun a ↦ restore (fill a) (k a) (keys a) (held a)) enc encBits := by
  have dec := (Decoder.list Decoder.bits).computableInPolyTime
  have front := listTakeWithInput (dec.comp hw) hk
  have tail := listDropWithInput (dec.comp hp) (length_list' front)
  exact bitsAppend (front.of_enc_eq fun _ ↦ rfl)
    (padArchive_time hf (tail.of_enc_eq fun _ ↦ rfl))

@[fun_prop] theorem rebuild_time (hf : ComputableInPolyTime fill enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) (hh : ComputableInPolyTime hello enc encBits)
    (hi : ComputableInPolyTime inner enc encBits) (hx : ComputableInPolyTime x enc encUnary)
    (hw : ComputableInPolyTime held enc encBits) :
    ComputableInPolyTime (fun a ↦ rebuild (fill a) (k a) (hello a) (inner a) (x a) (held a))
      enc encBits :=
  ((Inspect.qTag_time hh).decide_eq' (.const 0)).ite_decide
    (restore_time hf hk (archivedKeys_time (right_time hh) hk hi hx) hw) hw

@[fun_prop] theorem replace_time (hs : ComputableInPolyTime s enc encBits)
    (hw : ComputableInPolyTime held enc encBits) :
    ComputableInPolyTime (fun a ↦ replace (s a) (held a)) enc encBits :=
  pair_time (left_time hs) (pair_time (left_time (right_time hs))
    (pair_time (left_time (right_time (right_time hs)))
      (pair_time (left_time (right_time (right_time (right_time hs)))) hw)))

@[fun_prop] theorem edit_time (hf : ComputableInPolyTime fill enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) (hh : ComputableInPolyTime hello enc encBits)
    (hi : ComputableInPolyTime inner enc encBits) (hx : ComputableInPolyTime x enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ edit (fill a) (k a) (hello a) (inner a) (x a) (d a) (y a))
      enc encBits := by
  have snap := right_time hy
  have w := right_time (right_time (right_time (right_time snap)))
  have out := rebuild_time hf hk hh hi hx (keep_time hd w)
  exact ((Inspect.qTag_time hy).decide_eq' (.const 5)).ite_decide
    (labelWord_time (.const 5) (replace_time snap out)) hy

end

variable (S : Setup P bits) (W : Wire P) (z Q : Nat) (fill : (P z).SK) (k : Nat)

theorem keep_value (d : Nat) (held : Select.Book (P z)) :
    keep d (bookCode S W z held) = bookCode S W z (held.take d) := by
  simp only [keep, bookCode, TreeStack.bits_list, List.map_take]

theorem restore_value (keys : List (P z).PK) (held : Select.Book (P z)) :
    restore (message S z fill) k (encList encBits (keys.map (W.pk z))) (bookCode S W z held) =
      bookCode S W z (Redact.restore fill k keys held) := by
  simp only [restore, bookCode, TreeStack.bits_list, List.length_take, List.length_map,
    ← List.map_drop, padArchive_value, Redact.restore, List.map_append, List.map_take,
    encList_append]

theorem wallet_value (v : Snapshot (User M) (P z)) :
    wallet (snapshotCode S W z v) = bookCode S W z v.held := by
  simp only [wallet, snapshotCode, localWord, right_pair, bookCode]

theorem replace_value (v : Snapshot (User M) (P z)) (held : Select.Book (P z)) :
    replace (snapshotCode S W z v) (bookCode S W z held) =
      snapshotCode S W z { v with held := held } := by
  simp only [replace, snapshotCode, localWord, left_pair, right_pair, bookCode]

theorem edit_value (hello : Response (User M) (P z) (bits z)) (inner : Veil.Cache (User M) (P z))
    (li : Public.boundary inner ≤ Q+2) (p : Veil.Plan (User M)) (d : Nat) (x : User M)
    (y : Response (User M) (P z) (bits z)) :
    edit (message S z fill) k (responseCode S W z hello) (publicCache W z Q inner) x.val
      (p d x).value (responseCode S W z y) =
    responseCode S W z (Redact.rebuild fill k hello inner (.compromise x)
      (Veil.trim p d (.compromise x) y)) := by
  rcases y with (_|_|_|_|_|⟨v⟩) | (_|_)
  all_goals
    simp only [edit, qTag, responseCode, replyCode, labelWord, left_pair, unaryWord_length]
  all_goals try rfl
  simp only [ite_true, right_pair, wallet_value, keep_value, Veil.trim, Redact.rebuild]
  rcases hello with (⟨pki⟩|_|_|_|_|_) | (_|_)
  · simp only [rebuild, qTag, left_pair, right_pair,
      unaryWord_length, publicCache, ite_true, archivedKeys_value W z Q pki k inner x li,
      restore_value, replace_value]
  all_goals
    simp only [rebuild, qTag, left_pair, unaryWord_length]
    exact congrArg (labelWord 5) (replace_value S W z v (v.held.take (p d x).value))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.TrimClient

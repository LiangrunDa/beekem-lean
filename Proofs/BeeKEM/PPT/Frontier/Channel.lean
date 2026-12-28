module

public import Proofs.BeeKEM.PPT.Frontier.UseTable
public import Proofs.BeeKEM.PPT.Frontier.TreePaths
public import Proofs.BeeKEM.PPT.Frontier.Wallet
public import Proofs.BeeKEM.PPT.Frontier.Cache
public import Proofs.BeeKEM.PPT.Frontier.ClientHost

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open IdealSecret (Bits)

def entryWord (i u : Nat) (past msg : Word) : Word :=
  pair (unaryWord i) (pair (unaryWord u) (pair past msg))

def entryCode (W : Wire P) (z : Nat) (e : Live.Entry (User M) (P z)) :=
  entryWord e.id e.author.val (viewCode e.parents) (msgCode W z e.msg)

def localWord (s : Word) (n : Nat) (t hist held : Word) : Word :=
  pair s (pair (unaryWord n) (pair t (pair hist held)))

def snapshotCode (S : Setup P bits) (W : Wire P) (z : Nat) (v : Snapshot (User M) (P z)) :=
  localWord (viewCode v.seen) v.count (maybeCode (treeCode W z) v.publicTree)
    (encList encBits (v.messages.map (entryCode W z)))
    (encList encBits (v.held.map (pairCode S W z)))

def labelWord (id : Nat) (data : Word) := pair (unaryWord id) data

def replyCode (S : Setup P bits) (W : Wire P) (z : Nat) : Reply (User M) (P z) → Word
  | .ready pki => labelWord 0 (publicCode W z pki)
  | .denied => labelWord 1 []
  | .created u pk => labelWord 2 (pair (unaryWord u.val) (W.pk z pk))
  | .published c e => labelWord 3 (pair (unaryWord c) (entryCode W z e))
  | .delivered i => labelWord 4 (unaryWord i)
  | .snapshot v => labelWord 5 (snapshotCode S W z v)

def responseCode (S : Setup P bits) (W : Wire P) (z : Nat) :
    Phase.Answer (User M) (P z) (bits z) → Word
  | .inl y => replyCode S W z y
  | .inr none => labelWord 6 []
  | .inr (some t) => labelWord 7 (List.ofFn t)

def channel (S : Setup P bits) (W : Wire P) (m : Nat → Nat) : Channel P bits m where
  request _ := requestCode
  response := fun z ↦ responseCode S W z

def stateCode (W : Wire P) (z Q : Nat) (s : Public.State (User M) (P z)) : Word :=
  pair (maybeCode (groupCode W z Q) s.1) (usedCode Q s.2)

def hostWord (st : Word) (i : Nat) (log : Word) (win : Bool) :=
  pair st (pair (unaryWord i) (pair log (flagCode win)))

def historyHost (W : Wire P) (m q : Nat → Nat) : HostCode P m where
  host z s i log win := hostWord (stateCode W z (q z) s) i (logCode log) win
  report z := reportCode (q z)

def outcome (st : Word) (op : Nat) (seen y : Word) :=
  pair st (pair (unaryWord op) (pair seen y))

abbrev PublicAnswer (D : Suite) (M n : Nat) :=
  Answer (Public.State (User M) D) (Option (Phase.Answer (User M) D n))

def resultCode (S : Setup P bits) (W : Wire P) (z Q : Nat)
    (a : PublicAnswer (P z) M (bits z)) :=
  outcome (stateCode W z Q a.state) a.op (viewCode a.seen) (maybeCode (responseCode S W z) a.reply)

def proceed (accepted : Bool) (w : Word) : Word := if accepted then present w else absent

theorem proceed_value {Y : Type} (f : Y → Word) (ok : Bool) (y : Y) :
    proceed ok (f y) = maybeCode f (if ok then some y else none) := by
  cases ok <;> rfl

def readEntry (g : Word) (i : Nat) : Word :=
  entryWord i (get (authors g) i).length (get (edges g) i) (get (messages g) i)

theorem readEntry_value (W : Wire P) (z Q : Nat) (g : Public.Group (User M) (P z))
    {i : Nat} (hi : i < Q+2) :
    readEntry (groupCode W z Q g) i = entryCode W z (g.entry i) := by
  rw [readEntry, authors_user W z Q g hi, edges_value, get_dagCode_of_lt g.net.dag hi,
    messages_value, get_msgArray W z Q g.net hi]
  rfl

def readHistory (g v : Word) : Word :=
  encList encBits ((viewRead v).map (readEntry g))

theorem readHistory_value (W : Wire P) (z Q : Nat) (g : Public.Group (User M) (P z))
    (le : g.rank ≤ Q+2) (x : User M) :
    readHistory (groupCode W z Q g) (viewCode (g.inbox x)) =
      encList encBits ((g.history x).map (entryCode W z)) := by
  rw [readHistory, viewRead_value, Public.Group.history, List.map_map]
  apply congrArg (encList encBits)
  exact List.map_congr_left fun i hi ↦ readEntry_value W z Q g
    (inbox_bound Q g le x i ((Finset.mem_sort _).mp hi))

@[fun_prop] theorem entryWord_time {i u : A → Nat} {past msg : A → Word}
    (hi : ComputableInPolyTime i enc encUnary) (hu : ComputableInPolyTime u enc encUnary)
    (hpast : ComputableInPolyTime past enc encBits) (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun x ↦ entryWord (i x) (u x) (past x) (msg x)) enc encBits := by
  unfold entryWord
  fun_prop

@[fun_prop] theorem localWord_time {s t hist held : A → Word} {n : A → Nat}
    (hs : ComputableInPolyTime s enc encBits) (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encBits) (hhist : ComputableInPolyTime hist enc encBits)
    (hheld : ComputableInPolyTime held enc encBits) :
    ComputableInPolyTime (fun x ↦ localWord (s x) (n x) (t x) (hist x) (held x)) enc encBits := by
  unfold localWord
  fun_prop

@[fun_prop] theorem labelWord_time {tag : A → Nat} {data : A → Word}
    (htag : ComputableInPolyTime tag enc encUnary) (hdata : ComputableInPolyTime data enc encBits) :
    ComputableInPolyTime (fun x ↦ labelWord (tag x) (data x)) enc encBits := by
  unfold labelWord
  fun_prop

@[fun_prop] theorem hostWord_time {st log : A → Word} {i : A → Nat} {win : A → Bool}
    (hst : ComputableInPolyTime st enc encBits) (hi : ComputableInPolyTime i enc encUnary)
    (hlog : ComputableInPolyTime log enc encBits) (hwin : ComputableInPolyTime win enc encBool) :
    ComputableInPolyTime (fun x ↦ hostWord (st x) (i x) (log x) (win x)) enc encBits := by
  unfold hostWord
  fun_prop

@[fun_prop] theorem outcome_time {st seen y : A → Word} {op : A → Nat}
    (hst : ComputableInPolyTime st enc encBits) (hop : ComputableInPolyTime op enc encUnary)
    (hseen : ComputableInPolyTime seen enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun x ↦ outcome (st x) (op x) (seen x) (y x)) enc encBits := by
  unfold outcome
  fun_prop

@[fun_prop] theorem proceed_time {ok : A → Bool} {w : A → Word}
    (hok : ComputableInPolyTime ok enc encBool) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ proceed (ok x) (w x)) enc encBits := hok.ite (present_time hw) (.const absent)

@[fun_prop] theorem readEntry_time {g : A → Word} {i : A → Nat}
    (hg : ComputableInPolyTime g enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ readEntry (g x) (i x)) enc encBits := by
  unfold readEntry
  fun_prop

@[fun_prop] theorem readHistory_time {g v : A → Word}
    (hg : ComputableInPolyTime g enc encBits) (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x ↦ readHistory (g x) (v x)) enc encBits := by
  have e := readEntry_time (ComputableInPolyTime.fst encBits encUnary)
    (ComputableInPolyTime.snd encBits encUnary)
  exact (mapWith e hg (viewRead_time hv)).of_enc_eq fun _ ↦ rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

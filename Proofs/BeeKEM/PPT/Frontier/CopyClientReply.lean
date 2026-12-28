module

public import Proofs.BeeKEM.PPT.Frontier.CopyClientLabel

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies.Client

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Levels Agreement
open Select.Meter (Actor)
open Inspect (qTag qWho qSeen qTag_time qWho_time qSeen_time)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {M Q z : Nat} {A : Type} {enc : A ↪ Word}

def repack (M Q x : Nat) (table hist held : Word) : Word :=
  encList encBits ((list held).map fun t ↦
    pair (left t) (get table (locate M Q x hist (left t))))

def changeAnswer (M Q x : Nat) (table y : Word) : Word :=
  if qTag y = 5 then
    let s := right y
    let rows := repack M Q x table (left (qSeen s)) (TrimClient.wallet s)
    labelWord 5 (TrimClient.replace s rows)
  else y

def forward (M Q : Nat) (table req y : Word) : Word :=
  if qTag req = 5 then changeAnswer M Q (qWho req) table y else y

section

variable {M Q x : A → Nat} {table hist held req y : A → Word}

@[fun_prop] theorem repack_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hx : ComputableInPolyTime x enc encUnary)
    (hu : ComputableInPolyTime table enc encBits) (hh : ComputableInPolyTime hist enc encBits)
    (hw : ComputableInPolyTime held enc encBits) :
    ComputableInPolyTime (fun a ↦ repack (M a) (Q a) (x a) (table a) (hist a) (held a))
      enc encBits := by
  have rows := (Decoder.list Decoder.bits).computableInPolyTime.comp hw
  have base := ComputableInPolyTime.fst enc encBits
  have pk := left_time (ComputableInPolyTime.snd enc encBits)
  have idx := locate_time (hm.comp base) (hq.comp base) (hx.comp base) (hh.comp base) pk
  exact (mapWith (pair_time pk (get_time (hu.comp base) idx)) id' rows).of_enc_eq fun _ ↦ rfl

@[fun_prop] theorem changeAnswer_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hx : ComputableInPolyTime x enc encUnary)
    (hu : ComputableInPolyTime table enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ changeAnswer (M a) (Q a) (x a) (table a) (y a)) enc encBits := by
  have snap := right_time hy
  have rest := qSeen_time snap
  have rows := repack_time hm hq hx hu (left_time rest) (right_time rest)
  exact ((qTag_time hy).decide_eq' (.const 5)).ite_decide
    (labelWord_time (.const 5) (TrimClient.replace_time snap rows)) hy

@[fun_prop] theorem forward_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hu : ComputableInPolyTime table enc encBits)
    (hr : ComputableInPolyTime req enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ forward (M a) (Q a) (table a) (req a) (y a)) enc encBits :=
  ((qTag_time hr).decide_eq' (.const 5)).ite_decide
    (changeAnswer_time hm hq (qWho_time hr) hu hy) hy

end

variable (S : Setup P bits) (W : Wire P) (z : Nat) (u : Bank (P z) M Q)

theorem repack_value (x : User M) (v : Snapshot (User M) (P z)) :
    repack M Q x.val (encode S z u) (encList encBits (v.messages.map (entryCode W z)))
      (bookCode S W z v.held) = bookCode S W z (reissue u x v).held := by
  simp only [repack, bookCode, TreeStack.bits_list, reissue, List.map_map]
  apply congrArg (encList encBits)
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, pairCode, left_pair, locate_value, read_value]

theorem changeAnswer_value (x : User M) (y : Response (User M) (P z) (bits z)) :
    changeAnswer M Q x.val (encode S z u) (responseCode S W z y) =
      responseCode S W z (reply u (.compromise x) y) := by
  rcases y with (_|_|_|_|_|⟨v⟩) | (_|_)
  all_goals
    simp only [changeAnswer, qTag, responseCode, replyCode, labelWord, left_pair, unaryWord_length]
  all_goals try rfl
  have hist : left (qSeen (snapshotCode S W z v)) =
      encList encBits (v.messages.map (entryCode W z)) := by
    simp only [qSeen, snapshotCode, localWord, right_pair, left_pair]
  simp only [ite_true, right_pair, hist, TrimClient.wallet_value, repack_value,
    TrimClient.replace_value]
  rfl

theorem forward_value (req : Request (User M)) (y : Response (User M) (P z) (bits z)) :
    forward M Q (encode S z u) (requestCode req) (responseCode S W z y) =
      responseCode S W z (reply u req y) := by
  cases req <;> simp only [forward, qTag, qWho, requestCode, left_pair, right_pair,
    encUnary_apply, List.length_replicate]
  all_goals try rfl
  exact changeAnswer_value S W z u _ y

theorem reply_length (req : Request (User M)) (y : Response (User M) (P z) (bits z)) :
    (responseCode S W z (reply u req y)).length = (responseCode S W z y).length := by
  cases req with
  | compromise x =>
    rcases y with (_|_|_|_|_|⟨v⟩) | (_|_)
    all_goals try rfl
    simp only [reply, reissue, responseCode, replyCode, labelWord, snapshotCode, localWord,
      TreeStack.size_pair, Cslib.Encoding.length_encList, List.map_map, List.length_map,
      Function.comp_def, pairCode, message, List.length_ofFn, encBits_apply]
  | _ => rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies.Client

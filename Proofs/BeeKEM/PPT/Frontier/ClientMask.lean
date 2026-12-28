module

public import Proofs.BeeKEM.PPT.Frontier.ClientShadow
public import Proofs.BeeKEM.PPT.Frontier.ArchiveView

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

def reroute (req : Word) : Word :=
  if qTag req = 5 then
    let x := qWho req
    pair (unaryWord 0) (pair (unaryWord x) (pair (encList encUnary [x]) []))
  else req

def padArchive (fill ps : Word) : Word := encList encBits ((list ps).map fun w ↦ pair w fill)

variable (B : Builder)

def synthetic (fill : Word) (k : Nat) (hello outer inner : Word) (x : Nat) : Word :=
  let book := if qTag hello = 0 then padArchive fill (archivedKeys (right hello) k inner x) else []
  labelWord 5 (reportWord B outer x book)

def toUser (fill : Word) (k : Nat) (hello outer inner req y : Word) : Word :=
  if qTag req = 5 then synthetic B fill k hello outer inner (qWho req) else y

def keepInner (M Q : Nat) (inner req y : Word) : Word :=
  if qTag req = 5 then inner else updateCache B M Q inner req y

section

variable {m q x k : A → Nat} {req fill hello outer inner y ps : A → Word}

@[fun_prop] theorem reroute_time (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ reroute (req a)) enc encBits := by
  have u := Inspect.qWho_time hr
  have one : ComputableInPolyTime (fun a ↦ encList encUnary [qWho (req a)]) enc encBits :=
    ((ComputableInPolyTime.cons encUnary).comp (u.prod (.const []))).of_enc_eq fun _ ↦ rfl
  exact ((Inspect.qTag_time hr).decide_eq' (.const 5)).ite_decide
    (pair_time (.const _) (pair_time (unaryWord_time u) (pair_time one (.const [])))) hr

@[fun_prop] theorem padArchive_time (hf : ComputableInPolyTime fill enc encBits)
    (hp : ComputableInPolyTime ps enc encBits) :
    ComputableInPolyTime (fun a ↦ padArchive (fill a) (ps a)) enc encBits := by
  have w := ComputableInPolyTime.snd enc encBits
  have row := pair_time w (hf.comp (ComputableInPolyTime.fst enc encBits))
  exact (mapWith row id' ((Decoder.list Decoder.bits).computableInPolyTime.comp hp)).of_enc_eq
    fun _ ↦ rfl

@[fun_prop] theorem synthetic_time (hf : ComputableInPolyTime fill enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) (hh : ComputableInPolyTime hello enc encBits)
    (ho : ComputableInPolyTime outer enc encBits) (hi : ComputableInPolyTime inner enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ synthetic B (fill a) (k a) (hello a) (outer a) (inner a) (x a))
      enc encBits := by
  have keys := archivedKeys_time (right_time hh) hk hi hx
  have book := ((Inspect.qTag_time hh).decide_eq' (.const 0)).ite_decide
    (padArchive_time hf keys) (.const [])
  exact labelWord_time (.const 5) (reportWord_time B ho hx book)

@[fun_prop] theorem toUser_time (hf : ComputableInPolyTime fill enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) (hh : ComputableInPolyTime hello enc encBits)
    (ho : ComputableInPolyTime outer enc encBits) (hi : ComputableInPolyTime inner enc encBits)
    (hr : ComputableInPolyTime req enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ toUser B (fill a) (k a) (hello a) (outer a) (inner a)
      (req a) (y a)) enc encBits :=
  ((Inspect.qTag_time hr).decide_eq' (.const 5)).ite_decide
    (synthetic_time B hf hk hh ho hi (Inspect.qWho_time hr)) hy

@[fun_prop] theorem keepInner_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hi : ComputableInPolyTime inner enc encBits)
    (hr : ComputableInPolyTime req enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ keepInner B (m a) (q a) (inner a) (req a) (y a))
      enc encBits :=
  ((Inspect.qTag_time hr).decide_eq' (.const 5)).ite_decide hi (updateCache_time B hm hq hi hr hy)

end

theorem reroute_value (d : Nat) (req : Request (User M)) :
    reroute (requestCode req) = requestCode (Veil.send (Veil.quiet _) d req) := by
  cases req <;> simp only [reroute, requestCode, qTag, qWho, left_pair, right_pair,
    encUnary_apply, List.length_replicate] <;> rfl

variable (S : Setup P bits) (W : Wire P) (z Q : Nat) (fill : (P z).SK) (k d : Nat)
    (hello : Response (User M) (P z) (bits z)) (outer inner : Veil.Cache (User M) (P z))

theorem padArchive_value (ps : List (P z).PK) :
    padArchive (message S z fill) (encList encBits (ps.map (W.pk z))) =
      bookCode S W z (ps.map fun x ↦ (x,fill)) := by
  simp only [padArchive, TreeStack.bits_list, List.map_map, Function.comp_def, bookCode, pairCode]

theorem synthetic_value (x : User M) (lo : Public.boundary outer ≤ Q+2)
    (li : Public.boundary inner ≤ Q+2) :
    synthetic B (message S z fill) k (responseCode S W z hello) (publicCache W z Q outer)
      (publicCache W z Q inner) x.val =
    responseCode S W z (Redact.rebuild fill k hello inner (.compromise x)
      (.inl (.snapshot (Veil.blank outer x)))) := by
  rcases hello with (⟨pki⟩|_|_|_|_|_) | (_|_)
  · simp only [synthetic, publicCache, qTag, responseCode, replyCode, labelWord, left_pair,
      right_pair, unaryWord_length, ite_true, archivedKeys_value W z Q pki k inner x li,
      padArchive_value, reportWord_value B S W z Q outer x _ lo, Redact.rebuild, Redact.restore,
      Veil.blank, List.take_nil, List.length_nil, List.drop_zero, List.nil_append]
    rfl
  all_goals
    simp only [synthetic, publicCache, qTag, responseCode, replyCode, labelWord, left_pair,
      unaryWord_length]
    exact congrArg (labelWord 5) (blankWord_value B S W z Q outer x lo)

theorem toUser_value (lo : Public.boundary outer ≤ Q+2) (li : Public.boundary inner ≤ Q+2)
    (req : Request (User M)) (y : Response (User M) (P z) (bits z)) :
    toUser B (message S z fill) k (responseCode S W z hello) (publicCache W z Q outer)
      (publicCache W z Q inner) (requestCode req) (responseCode S W z y) =
    responseCode S W z (Redact.rebuild fill k hello inner req
      (Veil.answer (Veil.quiet _) d outer req y)) := by
  cases req with
  | compromise x =>
    simp only [toUser, requestCode, qTag, qWho, left_pair, right_pair,
      encUnary_apply, List.length_replicate, ite_true]
    exact synthetic_value B S W z Q fill k hello outer inner x lo li
  | _ =>
    simp only [toUser, requestCode, qTag, left_pair, encUnary_apply, List.length_replicate]
    rfl

theorem keepInner_value (lt : Public.boundary inner < Q+2) (req : Request (User M))
    (y : Response (User M) (P z) (bits z)) :
    keepInner B M Q (publicCache W z Q inner) (requestCode req) (responseCode S W z y) =
    publicCache W z Q (Veil.record inner req (Veil.answer (Veil.quiet _) d outer req y)) := by
  unfold keepInner
  rw [updateCache_value B S W z Q inner lt req y]
  cases req with
  | compromise x =>
    simp only [requestCode, qTag, left_pair, encUnary_apply, List.length_replicate, ite_true]
    cases inner <;> rfl
  | _ =>
    simp only [requestCode, qTag, left_pair, encUnary_apply, List.length_replicate]
    rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView

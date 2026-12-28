module

public import Proofs.BeeKEM.PPT.Frontier.TrimClientBook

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

def send (v : Nat) (req : Word) := if v = 0 then reroute req else req

def reply (fill : Word) (k : Nat) (hello outer inner : Word) (v : Nat) (req y : Word) : Word :=
  if v = 0 then toUser treeBuilder fill k hello outer inner req y
  else if qTag req = 5 then edit fill k hello inner (qWho req) v y else y

def update (M Q : Nat) (inner : Word) (v : Nat) (req y : Word) : Word :=
  if v = 0 then keepInner treeBuilder M Q inner req y
  else updateCache treeBuilder M Q inner req y

section

variable {m q v k : A → Nat} {fill hello outer inner req y : A → Word}

@[fun_prop] theorem send_time (hv : ComputableInPolyTime v enc encUnary)
    (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ send (v a) (req a)) enc encBits :=
  (hv.decide_eq' (.const 0)).ite_decide (reroute_time hr) hr

@[fun_prop] theorem reply_time (hf : ComputableInPolyTime fill enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) (hh : ComputableInPolyTime hello enc encBits)
    (ho : ComputableInPolyTime outer enc encBits) (hi : ComputableInPolyTime inner enc encBits)
    (hv : ComputableInPolyTime v enc encUnary) (hr : ComputableInPolyTime req enc encBits)
    (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ reply (fill a) (k a) (hello a) (outer a) (inner a)
      (v a) (req a) (y a)) enc encBits :=
  (hv.decide_eq' (.const 0)).ite_decide (toUser_time treeBuilder hf hk hh ho hi hr hy)
    (((Inspect.qTag_time hr).decide_eq' (.const 5)).ite_decide
      (edit_time hf hk hh hi (Inspect.qWho_time hr) hv hy) hy)

@[fun_prop] theorem update_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hi : ComputableInPolyTime inner enc encBits)
    (hv : ComputableInPolyTime v enc encUnary) (hr : ComputableInPolyTime req enc encBits)
    (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ update (m a) (q a) (inner a) (v a) (req a) (y a)) enc encBits :=
  (hv.decide_eq' (.const 0)).ite_decide (keepInner_time treeBuilder hm hq hi hr hy)
    (updateCache_time treeBuilder hm hq hi hr hy)

end

def Valid (p : Veil.Plan (User M)) (d v : Nat) (req : Request (User M)) : Prop :=
  ∀ x, req = .compromise x → v = (p d x).value

variable {p : Veil.Plan (User M)} {d v : Nat} {req : Request (User M)}

theorem send_value (ok : Valid p d v req) :
    send v (requestCode req) = requestCode (Veil.send p d req) := by
  rw [send, reroute_value d]
  cases req with
  | compromise x =>
    rw [ok x rfl, Veil.send, Veil.send]
    split <;> rfl
  | _ => split <;> rfl

variable {D : Suite} {N : Nat}

theorem answer_zero (ok : Valid p d v req) (zero : v = 0) (outer : Veil.Cache (User M) D)
    (y : Response (User M) D N) :
    Veil.answer p d outer req y = Veil.answer (Veil.quiet _) d outer req y := by
  cases req with
  | compromise x =>
    rw [Veil.answer, ← ok x rfl, ite_eq_left zero]
    rfl
  | _ => rfl

theorem answer_pos (ok : Valid p d v req) (pos : v ≠ 0) (outer : Veil.Cache (User M) D)
    (y : Response (User M) D N) :
    Veil.answer p d outer req y = Veil.trim p d req y := by
  cases req with
  | compromise x => rw [Veil.answer, ← ok x rfl, ite_eq_right pos]
  | _ => rfl

variable (S : Setup P bits) (W : Wire P) (z Q : Nat) (fill : (P z).SK) (k : Nat)
    (hello : Response (User M) (P z) (bits z)) (outer inner : Veil.Cache (User M) (P z))

theorem reply_value (lo : Public.boundary outer ≤ Q+2) (li : Public.boundary inner ≤ Q+2)
    (ok : Valid p d v req) (y : Response (User M) (P z) (bits z)) :
    reply (message S z fill) k (responseCode S W z hello) (publicCache W z Q outer)
      (publicCache W z Q inner) v (requestCode req) (responseCode S W z y) =
    responseCode S W z (Redact.rebuild fill k hello inner req (Veil.answer p d outer req y)) := by
  by_cases zero : v = 0
  · rw [reply, ite_eq_left zero, answer_zero ok zero]
    exact toUser_value treeBuilder S W z Q fill k d hello outer inner lo li req y
  rw [reply, ite_eq_right zero, answer_pos ok zero]
  cases req with
  | compromise x =>
    rw [ok x rfl]
    simp only [requestCode, qTag, qWho, left_pair, right_pair, size_unary, ite_true]
    exact edit_value S W z Q fill k hello inner li p d x y
  | _ =>
    simp only [requestCode, qTag, left_pair, size_unary]
    rfl

theorem update_value (lt : Public.boundary inner < Q+2)
    (ok : Valid p d v req) (y : Response (User M) (P z) (bits z)) :
    update M Q (publicCache W z Q inner) v (requestCode req) (responseCode S W z y) =
    publicCache W z Q (Veil.record inner req (Veil.answer p d outer req y)) := by
  by_cases zero : v = 0
  · rw [update, ite_eq_left zero, answer_zero ok zero]
    exact keepInner_value treeBuilder S W z Q d outer inner lt req y
  rw [update, ite_eq_right zero, answer_pos ok zero, Redact.record_trim]
  exact updateCache_value treeBuilder S W z Q inner lt req y

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.TrimClient

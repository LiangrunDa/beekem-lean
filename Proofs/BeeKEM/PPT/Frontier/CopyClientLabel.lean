module

public import Proofs.BeeKEM.PPT.Frontier.CopyBase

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

def hit (x : Nat) (pk e : Word) : Bool :=
  let msg := qSeen e
  decide (qTag msg = 2) && decide (qWho msg = x) &&
    decide (left (left (right (right msg))) = pk)

def pos (M Q : Nat) (e : Word) : Nat :=
  let i := qTag e - 1
  M+1 + if i < Q+1 then i else 0

def locate (M Q x : Nat) (hist pk : Word) : Nat :=
  (((list hist).find? (hit x pk)).map (pos M Q)).getD x

theorem hit_value (W : Wire P) (z : Nat) (x : User M) (pk : (P z).PK)
    (e : Live.Entry (User M) (P z)) :
    hit x.val (W.pk z pk) (entryCode W z e) = matchesKey x pk e := by
  cases h : e.msg <;> simp [matchesKey, hit, entryCode, entryWord, qTag, qWho, qSeen, h,
    msgCode, addMsg, removeMsg, updateMsg, patchCode, left_pair, right_pair,
    encUnary_apply, Fin.val_inj, (W.pk z).injective.eq_iff]

theorem pos_value (W : Wire P) (z Q : Nat) (e : Live.Entry (User M) (P z)) :
    pos M Q (entryCode W z e) = M + 1 + (Repeated.slot Q e.id).val := by
  simp only [pos, qTag, entryCode, entryWord, left_pair, unaryWord_length, Repeated.slot]
  split <;> rfl

theorem locate_value (W : Wire P) (z Q : Nat) (x : User M) (v : Snapshot (User M) (P z))
    (pk : (P z).PK) :
    locate M Q x.val (encList encBits (v.messages.map (entryCode W z))) (W.pk z pk) =
      (finSumFinEquiv (label Q x v pk)).val := by
  have same : hit x.val (W.pk z pk) ∘ entryCode (M := M) W z = matchesKey x pk :=
    funext (hit_value W z x pk)
  rw [locate, TreeStack.bits_list, List.find?_map, same, label]
  cases v.messages.find? (matchesKey x pk) with
  | none => rfl
  | some e => exact pos_value W z Q e

theorem read_value (S : Setup P bits) (z : Nat) (u : Bank (P z) M Q)
    (c : Neighborhood.Coord M Q) :
    get (encode S z u) (finSumFinEquiv c).val = message S z (u c) := by
  rw [encode, get_arr, Equiv.symm_apply_apply]

@[fun_prop] theorem hit_time {x : A → Nat} {pk e : A → Word}
    (hx : ComputableInPolyTime x enc encUnary) (hp : ComputableInPolyTime pk enc encBits)
    (he : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun a ↦ hit (x a) (pk a) (e a)) enc encBool := by
  have msg := qSeen_time he
  have key := left_time (left_time (right_time (right_time msg)))
  exact bool_and' (bool_and' ((qTag_time msg).decide_eq' (.const 2))
    ((qWho_time msg).decide_eq' hx)) (key.decide_eq' hp)

@[fun_prop] theorem pos_time {M Q : A → Nat} {e : A → Word}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (he : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun a ↦ pos (M a) (Q a) (e a)) enc encUnary := by
  have i := unary_sub' (qTag_time he) (.const 1)
  exact unary_add' (unary_add' hm (.const 1))
    ((unary_lt' i (unary_add' hq (.const 1))).ite_decide i (.const 0))

@[fun_prop] theorem locate_time {M Q x : A → Nat} {hist pk : A → Word}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) (hh : ComputableInPolyTime hist enc encBits)
    (hp : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a ↦ locate (M a) (Q a) (x a) (hist a) (pk a)) enc encUnary := by
  have rows := (Decoder.list Decoder.bits).computableInPolyTime.comp hh
  have base := ComputableInPolyTime.fst enc encBits
  have e := ComputableInPolyTime.snd enc encBits
  have found := findWith (hit_time (hx.comp base) (hp.comp base) e) id' rows
  exact optionGetDWithInput (optionMapWithInput (f := fun a ↦ pos (M a) (Q a))
    found (pos_time (hm.comp base) (hq.comp base) e)) hx

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies.Client

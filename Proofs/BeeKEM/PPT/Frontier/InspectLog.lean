module

public import Proofs.BeeKEM.PPT.Frontier.InspectBatches
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

def qTag (e : Word) := (left e).length
def qWho (e : Word) := (left (right e)).length
def qTarget (e : Word) := (left (right (right e))).length
def qSeen (e : Word) := right (right (right e))
def qOp (e : Word) := (qSeen e).length

variable {e : A → Word}

@[fun_prop] theorem qTag_time (h : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun a ↦ qTag (e a)) enc encUnary :=
  length_bits.comp (left_time h)

@[fun_prop] theorem qWho_time (h : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun a ↦ qWho (e a)) enc encUnary :=
  length_bits.comp (left_time (right_time h))

@[fun_prop] theorem qTarget_time (h : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun a ↦ qTarget (e a)) enc encUnary :=
  length_bits.comp (left_time (right_time (right_time h)))

@[fun_prop] theorem qSeen_time (h : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun a ↦ qSeen (e a)) enc encBits :=
  right_time (right_time (right_time h))

@[fun_prop] theorem qOp_time (h : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun a ↦ qOp (e a)) enc encUnary :=
  length_bits.comp (qSeen_time h)

def someBelow (n : Nat) (f : Nat → Bool) : Bool := (List.range n).any f

theorem someBelow_iff {n : Nat} {f : Nat → Bool} :
    someBelow n f = true ↔ ∃ i : Fin n, f i.val = true := by
  simp only [someBelow, List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨i,h,p⟩ ↦ ⟨⟨i,h⟩,p⟩, fun ⟨i,p⟩ ↦ ⟨i.val,i.isLt,p⟩⟩

@[fun_prop] theorem someBelow_time {n : A → Nat} {f : A → Nat → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime (fun a : A × Nat ↦ f a.1 a.2) (encProd enc encUnary) encBool) :
    ComputableInPolyTime (fun a ↦ someBelow (n a) (f a)) enc encBool :=
  anyWith hf id' (unary_range' hn)

def someUpdate (log : Word) (p : Nat → Nat → Bool) : Bool :=
  (list log).any fun e ↦ if qTag e = 3 then p (qWho e) (qOp e) else false

def allUpdate (log : Word) (p : Nat → Nat → Bool) : Bool :=
  !someUpdate log (fun x i ↦ !p x i)

def hasUpgrade (log : Word) (x i : Nat) := someUpdate log fun y j ↦ decide (y = x ∧ j = i)

def someChallenge (log : Word) (p : Nat → Bool) : Bool :=
  (list log).any fun e ↦ if qTag e = 4 then p (qOp e) else false

def allChallenge (log : Word) (p : Nat → Bool) : Bool :=
  !someChallenge log (fun i ↦ !p i)

def allLeak (log : Word) (p : Nat → Word → Bool) : Bool :=
  (list log).all fun e ↦ if qTag e = 5 then p (qWho e) (qSeen e) else true

def hasJoin (log : Word) (x i : Nat) : Bool :=
  (list log).any fun e ↦ decide (qTag e = 1 ∧ qTarget e = x ∧ qOp e = i)

def hasCreate (log : Word) (x : Nat) : Bool :=
  (list log).any fun e ↦ decide (qTag e = 0 ∧ qWho e = x ∧ qOp e = 0)

section Correct
variable (qs : List (Query (User M)))

theorem someUpdate_iff (p : Nat → Nat → Bool) :
    someUpdate (logCode qs) p = true ↔ ∃ x i, Query.update x i ∈ qs ∧ p x.val i = true := by
  rw [someUpdate, list_logCode, List.any_map, List.any_eq_true]
  constructor
  · rintro ⟨e,h,hit⟩
    cases e <;> simp [Function.comp, qTag, qWho, qOp, qSeen, queryCode, left_pair, right_pair] at hit
    exact ⟨_,_,h,hit⟩
  · rintro ⟨x,i,h,hit⟩
    exact ⟨_,h, by simp [qTag, qWho, qOp, qSeen, queryCode, left_pair, right_pair, hit]⟩

theorem allUpdate_iff (p : Nat → Nat → Bool) :
    allUpdate (logCode qs) p = true ↔ ∀ x i, Query.update x i ∈ qs → p x.val i = true := by
  rw [allUpdate, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, someUpdate_iff]
  simp [not_and]

theorem hasUpgrade_iff (x : User M) (i : Nat) :
    hasUpgrade (logCode qs) x.val i = true ↔ Query.update x i ∈ qs := by
  rw [hasUpgrade, someUpdate_iff]
  simp [Fin.val_inj]

theorem someChallenge_iff (p : Nat → Bool) :
    someChallenge (logCode qs) p = true ↔ ∃ x n i, Query.challenge x n i ∈ qs ∧ p i = true := by
  rw [someChallenge, list_logCode, List.any_map, List.any_eq_true]
  constructor
  · rintro ⟨e,h,hit⟩
    cases e <;> simp [qTag, qOp, qSeen, queryCode, left_pair, right_pair] at hit
    exact ⟨_,_,_,h,hit⟩
  · rintro ⟨x,n,i,h,hit⟩
    exact ⟨_,h, by simp [qTag, qOp, qSeen, queryCode, left_pair, right_pair, hit]⟩

theorem allChallenge_iff (p : Nat → Bool) :
    allChallenge (logCode qs) p = true ↔ ∀ x n i, Query.challenge x n i ∈ qs → p i = true := by
  rw [allChallenge, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, someChallenge_iff]
  simp [not_and]

theorem allLeak_iff (p : Nat → Word → Bool) :
    allLeak (logCode qs) p = true ↔
      ∀ x s, Query.compromise x s ∈ qs → p x.val (viewCode s) = true := by
  rw [allLeak, list_logCode, List.all_map, List.all_eq_true]
  constructor
  · intro h x s hs
    simpa [qTag, qWho, qSeen, queryCode, left_pair, right_pair] using h _ hs
  · intro h e he
    cases e <;> simp [qTag, qWho, qSeen, queryCode, left_pair, right_pair]
    exact h _ _ he

theorem hasJoin_iff (x : User M) (i : Nat) :
    hasJoin (logCode qs) x.val i = true ↔ ∃ a, Query.add a x i ∈ qs := by
  rw [hasJoin, list_logCode, List.any_map, List.any_eq_true]
  constructor
  · rintro ⟨e,h,hit⟩
    cases e <;> simp [qTag, qTarget, qOp, qSeen, queryCode, left_pair, right_pair,
      Fin.val_inj] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨_,h⟩
  · rintro ⟨a,h⟩
    exact ⟨_,h,by simp [qTag, qTarget, qOp, qSeen, queryCode, left_pair, right_pair]⟩

theorem hasCreate_iff (x : User M) :
    hasCreate (logCode qs) x.val = true ↔ Query.create x 0 ∈ qs := by
  rw [hasCreate, list_logCode, List.any_map, List.any_eq_true]
  constructor
  · rintro ⟨e,h,hit⟩
    cases e <;> simp [qTag, qWho, qOp, qSeen, queryCode, left_pair, right_pair,
      Fin.val_inj] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact h
  · intro h
    exact ⟨_,h,by simp [qTag, qWho, qOp, qSeen, queryCode, left_pair, right_pair]⟩

end Correct

section Time
variable {log : A → Word} {x i : A → Nat}

@[fun_prop] theorem someUpdate_time {p : A → Nat → Nat → Bool}
    (hl : ComputableInPolyTime log enc encBits)
    (hp : ComputableInPolyTime (fun a : (A × Nat) × Nat ↦ p a.1.1 a.1.2 a.2)
      (encProd (encProd enc encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun a ↦ someUpdate (log a) (p a)) enc encBool := by
  have a := ComputableInPolyTime.fst enc encBits
  have r := ComputableInPolyTime.snd enc encBits
  have ok := hp.comp ((a.prod (qWho_time r)).prod (qOp_time r))
  exact anyWith (((qTag_time r).decide_eq' (.const 3)).ite_decide ok (.const false)) id'
    ((Decoder.list Decoder.bits).computableInPolyTime.comp hl)

@[fun_prop] theorem allUpdate_time {p : A → Nat → Nat → Bool}
    (hl : ComputableInPolyTime log enc encBits)
    (hp : ComputableInPolyTime (fun a : (A × Nat) × Nat ↦ p a.1.1 a.1.2 a.2)
      (encProd (encProd enc encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun a ↦ allUpdate (log a) (p a)) enc encBool :=
  bool_not.comp (someUpdate_time (p := fun a x i ↦ !p a x i) hl (bool_not.comp hp))

@[fun_prop] theorem hasUpgrade_time (hl : ComputableInPolyTime log enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ hasUpgrade (log a) (x a) (i a)) enc encBool := by
  have a := ComputableInPolyTime.fst enc encUnary
  have b := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have y := (ComputableInPolyTime.snd enc encUnary).comp b
  have j := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  have root := a.comp b
  exact someUpdate_time (p := fun a y j ↦ decide (y = x a ∧ j = i a)) hl
    (decide_and (y.decide_eq' (hx.comp root)) (j.decide_eq' (hi.comp root)))

@[fun_prop] theorem someChallenge_time {p : A → Nat → Bool}
    (hl : ComputableInPolyTime log enc encBits)
    (hp : ComputableInPolyTime (fun a : A × Nat ↦ p a.1 a.2) (encProd enc encUnary) encBool) :
    ComputableInPolyTime (fun a ↦ someChallenge (log a) (p a)) enc encBool := by
  have a := ComputableInPolyTime.fst enc encBits
  have r := ComputableInPolyTime.snd enc encBits
  exact anyWith (((qTag_time r).decide_eq' (.const 4)).ite_decide
    (hp.comp (a.prod (qOp_time r))) (.const false)) id'
    ((Decoder.list Decoder.bits).computableInPolyTime.comp hl)

@[fun_prop] theorem allChallenge_time {p : A → Nat → Bool}
    (hl : ComputableInPolyTime log enc encBits)
    (hp : ComputableInPolyTime (fun a : A × Nat ↦ p a.1 a.2) (encProd enc encUnary) encBool) :
    ComputableInPolyTime (fun a ↦ allChallenge (log a) (p a)) enc encBool :=
  bool_not.comp (someChallenge_time (p := fun a i ↦ !p a i) hl (bool_not.comp hp))

@[fun_prop] theorem allLeak_time {p : A → Nat → Word → Bool}
    (hl : ComputableInPolyTime log enc encBits)
    (hp : ComputableInPolyTime (fun a : (A × Nat) × Word ↦ p a.1.1 a.1.2 a.2)
      (encProd (encProd enc encUnary) encBits) encBool) :
    ComputableInPolyTime (fun a ↦ allLeak (log a) (p a)) enc encBool := by
  have a := ComputableInPolyTime.fst enc encBits
  have r := ComputableInPolyTime.snd enc encBits
  have ok := hp.comp ((a.prod (qWho_time r)).prod (qSeen_time r))
  exact allWith (((qTag_time r).decide_eq' (.const 5)).ite_decide ok (.const true)) id'
    ((Decoder.list Decoder.bits).computableInPolyTime.comp hl)

@[fun_prop] theorem hasJoin_time (hl : ComputableInPolyTime log enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ hasJoin (log a) (x a) (i a)) enc encBool := by
  have a := ComputableInPolyTime.fst enc encBits
  have r := ComputableInPolyTime.snd enc encBits
  have ok := decide_and ((qTag_time r).decide_eq' (.const 1))
    (decide_and ((qTarget_time r).decide_eq' (hx.comp a)) ((qOp_time r).decide_eq' (hi.comp a)))
  exact anyWith ok id' ((Decoder.list Decoder.bits).computableInPolyTime.comp hl)

@[fun_prop] theorem hasCreate_time (hl : ComputableInPolyTime log enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ hasCreate (log a) (x a)) enc encBool := by
  have a := ComputableInPolyTime.fst enc encBits
  have r := ComputableInPolyTime.snd enc encBits
  have ok := decide_and ((qTag_time r).decide_eq' (.const 0))
    (decide_and ((qWho_time r).decide_eq' (hx.comp a)) ((qOp_time r).decide_eq' (.const 0)))
  exact anyWith ok id' ((Decoder.list Decoder.bits).computableInPolyTime.comp hl)

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

module

public import Proofs.BeeKEM.PPT.Frontier.Delivery

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

def freshAt (x : Nat) (msg : Word) : Word :=
  let tag := (left msg).length
  let target := (left (right msg)).length
  let data := right (right msg)
  if target = x then
    if tag = 0 then present data
    else if tag = 2 then present (left (left data)) else absent
  else absent

def personalAt (g : Word) (x j : Nat) : Word :=
  if j = 0 then proceed (decide (x = founder g)) (originKey g)
  else freshAt x (get (messages g) (j-1))

def issuedAt (g : Word) (x i : Nat) : Bool :=
  (decide (i = 0) || inView (get (inboxes g) x) (i-1)) && hasEvent (personalAt g x i)

def issuedRows (g : Word) (x : Nat) : Word :=
  collectView (len (messages g) - 1) (issuedAt g x)

theorem hasEvent_code {Y : Type} (e : Y → Word) (o : Option Y) :
    hasEvent (maybeCode e o) = o.isSome := by
  cases o <;> simp only [hasEvent, maybeCode, present, absent, left_pair] <;> rfl

theorem len_tab (n : Nat) (f : Nat → Word) : len (tab n f) = n := by
  rw [len, list_tab, List.length_map, List.length_range]

variable (W : Wire P) (z Q : Nat) (g : Public.Group (User M) (P z)) (x : User M)

theorem freshAt_value (msg : Message (User M) (P z)) :
    freshAt x.val (msgCode W z msg) =
    maybeCode (W.pk z) (msg.fresh.bind fun a ↦ if a.1 = x then some a.2 else none) := by
  cases msg with
  | add y pk | remove y old | update y a old =>
    by_cases eq : y = x <;>
      simp [freshAt, msgCode, addMsg, removeMsg, updateMsg, patchCode, Message.fresh, left_pair,
        right_pair, encUnary_apply, Fin.val_inj, eq, maybeCode]

theorem personalAt_value {i : Nat} (hi : i < Q+3) :
    personalAt (groupCode W z Q g) x.val i = maybeCode (W.pk z) (g.net.personal x i) := by
  cases i with
  | zero =>
    simp only [personalAt, ite_true, founder_value, originKey_value, Fin.val_inj,
      Network.personal, proceed, decide_eq_true_eq]
    split <;> rfl
  | succ i =>
    rw [personalAt, ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, messages_value,
      get_msgArray W z Q g.net (show i < Q+2 by omega), freshAt_value]
    rfl

theorem issuedAt_iff {i : Nat} (hi : i < Q+3) :
    issuedAt (groupCode W z Q g) x.val i = true ↔ i ∈ g.net.issued (g.inbox x) x := by
  rw [issuedAt, personalAt_value W z Q g x hi, hasEvent_code, inboxes_user,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, inView_iff, Network.issued,
    Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
  cases i <;> simp

theorem issued_bound {D : Suite} (g : Public.Group (User M) D) (le : g.rank ≤ Q+2)
    (x : User M) (i : Nat) (hi : i ∈ g.net.issued (g.inbox x) x) : i < Q+3 := by
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp hi).1 with rfl|h
  · exact Nat.succ_pos _
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  exact Nat.succ_lt_succ (inbox_bound Q g le x _ hj)

theorem issuedRows_value (le : g.rank ≤ Q+2) :
    issuedRows (groupCode W z Q g) x.val = viewCode (g.net.issued (g.inbox x) x) := by
  rw [issuedRows, messages_value, msgArray, len_tab, show Q + 2 - 1 = Q+1 by omega]
  exact collectView_value (issued_bound Q g le x) (fun _ h ↦ issuedAt_iff W z Q g x h)

@[fun_prop] theorem freshAt_time {x : A → Nat} {msg : A → Word}
    (hx : ComputableInPolyTime x enc encUnary) (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun arg ↦ freshAt (x arg) (msg arg)) enc encBits := by
  have tag := length_bits.comp (left_time hmsg)
  have target := length_bits.comp (left_time (right_time hmsg))
  have data := right_time (right_time hmsg)
  exact (target.decide_eq' hx).ite_decide
    ((tag.decide_eq' (.const 0)).ite_decide (present_time data)
      ((tag.decide_eq' (.const 2)).ite_decide (present_time (left_time (left_time data)))
        (.const absent))) (.const absent)

@[fun_prop] theorem personalAt_time {g : A → Word} {x j : A → Nat}
    (hg : ComputableInPolyTime g enc encBits) (hx : ComputableInPolyTime x enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun arg ↦ personalAt (g arg) (x arg) (j arg)) enc encBits := by
  have first := proceed_time (hx.decide_eq' (founder_time hg)) (originKey_time hg)
  have later := freshAt_time hx (get_time (messages_time hg) (unary_sub' hj (.const 1)))
  exact (hj.decide_eq' (.const 0)).ite_decide first later

@[fun_prop] theorem issuedAt_time {g : A → Word} {x i : A → Nat}
    (hg : ComputableInPolyTime g enc encBits) (hx : ComputableInPolyTime x enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun arg ↦ issuedAt (g arg) (x arg) (i arg)) enc encBool := by
  have yes := inView_time (get_time (inboxes_time hg) hx) (unary_sub' hi (.const 1))
  exact bool_and' (bool_or' (hi.decide_eq' (.const 0)) yes) (hasEvent_time (personalAt_time hg hx hi))

@[fun_prop] theorem issuedRows_time {g : A → Word} {x : A → Nat}
    (hg : ComputableInPolyTime g enc encBits) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun arg ↦ issuedRows (g arg) (x arg)) enc encBits := by
  have size := unary_sub' (len_time (messages_time hg)) (.const 1)
  have p := ComputableInPolyTime.fst enc encUnary
  exact collectView_time (f := fun a ↦ issuedAt (g a) (x a)) size
    (issuedAt_time (hg.comp p) (hx.comp p) (ComputableInPolyTime.snd enc encUnary))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

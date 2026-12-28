module

public import Proofs.BeeKEMVariants.D1.Protocol.LogicPort

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Logic.Lookup

open Security Security.Live Security.Live.Wide
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open BeeKEMVariants.Dynamic

variable {A : Type} {enc : A ↪ Word} {M Q i j : Nat} {q : Fin Q} {f : Fin Q → Bool}

def table (f : Fin Q → Bool) : Word := List.ofFn f

def initial (q : Nat) := bitTab q fun _ ↦ false

def amend (q : Nat) (xs : Word) (now : Nat) (flag : Bool) :=
  bitTab q fun i ↦ if i = now then flag else readBit xs i

def indices (xs : Word) : List Nat := (List.range xs.length).filter (readBit xs)

def atSlot (xs : Word) (now j : Nat) : Nat :=
  let ids := indices xs
  if 0 < j ∧ j ≤ ids.length then ids.getD (j-1) 0 else now

def member (M : Nat) (xs : Word) (now j : Nat) : Nat := atSlot xs now j * (M+1)
def session (M : Nat) (xs : Word) (now j : Nat) : Nat := member M xs now j + M

def project (M : Nat) (xs : Word) (now : Nat) (key : Word) :=
  if (left key).length = 0 then member M xs now (right key).length else (right key).length

@[simp] theorem table_length (f : Fin Q → Bool) : (table f).length = Q := List.length_ofFn

theorem initial_value (Q : Nat) : initial Q = table (fun _ : Fin Q ↦ false) :=
  bitTab_value fun _ ↦ rfl

theorem amend_value (f : Fin Q → Bool) (q : Fin Q) (flag : Bool) :
    amend Q (table f) q.val flag = table (Function.update f q flag) := by
  apply bitTab_value
  intro i
  simp only [table, readBit_ofFn, Function.update_apply, Fin.val_inj]

theorem indices_value (f : Fin Q → Bool) :
    indices (table f) = ((List.finRange Q).filter f).map Fin.val := by
  have all : (List.finRange Q).map Fin.val = List.range Q := by
    refine List.ext_getElem (by simp) ?_
    intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    rfl
  rw [indices, table_length, ← all, List.filter_map]
  have same : readBit (table f) ∘ Fin.val = f := funext (readBit_ofFn f)
  rw [same]

theorem atSlot_value (f : Fin Q → Bool) (q : Fin Q) (j : Nat) :
    atSlot (table f) q.val j = ((Birth.lookup f j).getD q).val := by
  simp only [atSlot, indices_value, List.length_map]
  cases j with
  | zero => rfl
  | succ j =>
    rw [Birth.lookup]
    by_cases hi : j < ((List.finRange Q).filter f).length
    · rw [ite_eq_left ⟨Nat.zero_lt_succ _, hi⟩, Nat.add_sub_cancel,
        List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
        List.getElem?_eq_getElem hi]
      rfl
    · rw [ite_eq_right (fun h ↦ hi h.2), List.getElem?_eq_none (by omega)]
      rfl

theorem member_eq (M : Nat) (f : Fin Q → Bool) (q : Fin Q) (j : Nat) :
    member M (table f) q.val j = (Birth.member M ((Birth.lookup f j).getD q)).val := by
  rw [member, atSlot_value, Birth.member, Birth.slot_val]
  rfl

theorem member_value (idx : Stage.Index Q M) (q : Fin Q) (j : Nat) :
    member M (table idx.sent) q.val j = (Stage.memberOf idx q j).val :=
  member_eq M idx.sent q j

theorem session_eq (M : Nat) (f : Fin Q → Bool) (q : Fin Q) (j : Nat) :
    session M (table f) q.val j = (Birth.session M ((Birth.lookup f j).getD q)).val := by
  rw [session, member, atSlot_value, Birth.session, Birth.slot_val]
  rfl

theorem session_value (idx : Stage.Index Q M) (q : Fin Q) (j : Nat) :
    session M (table idx.sent) q.val j = (Stage.sessionOf idx q j).val :=
  session_eq M idx.sent q j

theorem member_bound (M : Nat) (f : Fin Q → Bool) (q : Fin Q) (j : Nat) :
    member M (table f) q.val j < Q*(M+1) := by
  rw [member_eq]
  exact Fin.isLt _

theorem session_bound (M : Nat) (f : Fin Q → Bool) (q : Fin Q) (j : Nat) :
    session M (table f) q.val j < Q*(M+1) := by
  rw [session_eq]
  exact Fin.isLt _

@[fun_prop] theorem initial_time {q : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun z ↦ initial (q z)) enc encBits := by
  exact bitTab_time (f := fun _ _ ↦ false) hq (.const false)

@[fun_prop] theorem amend_time {q : A → Nat} {xs : A → Word} {now : A → Nat} {flag : A → Bool}
    (hq : ComputableInPolyTime q enc encUnary)
    (hxs : ComputableInPolyTime xs enc encBits)
    (hnow : ComputableInPolyTime now enc encUnary)
    (hflag : ComputableInPolyTime flag enc encBool) :
    ComputableInPolyTime (fun z ↦ amend (q z) (xs z) (now z) (flag z)) enc encBits := by
  unfold amend
  apply bitTab_time hq
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  exact (i.decide_eq' (hnow.comp p)).ite_decide (hflag.comp p)
    (readBit_time.comp ((hxs.comp p).prod i))

@[fun_prop] theorem indices_time {xs : A → Word}
    (hxs : ComputableInPolyTime xs enc encBits) :
    ComputableInPolyTime (fun z ↦ indices (xs z)) enc (encList encUnary) := by
  exact filterWith readBit_time hxs (unary_range' (length_bits.comp hxs))

@[fun_prop] theorem atSlot_time {xs : A → Word} {now : A → Nat} {j : A → Nat}
    (hxs : ComputableInPolyTime xs enc encBits)
    (hnow : ComputableInPolyTime now enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z ↦ atSlot (xs z) (now z) (j z)) enc encUnary := by
  have rows := indices_time hxs
  have valid := decide_and (unary_lt' (.const 0) hj) (unary_le' hj (length_list' rows))
  exact valid.ite_decide (listGetDWithInput rows (unary_sub' hj (.const 1)) 0) hnow

@[fun_prop] theorem member_time {m : A → Nat} {xs : A → Word} {now : A → Nat} {j : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary)
    (hxs : ComputableInPolyTime xs enc encBits)
    (hnow : ComputableInPolyTime now enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z ↦ member (m z) (xs z) (now z) (j z)) enc encUnary := by
  unfold member
  fun_prop

@[fun_prop] theorem session_time {m : A → Nat} {xs : A → Word} {now : A → Nat} {j : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary)
    (hxs : ComputableInPolyTime xs enc encBits)
    (hnow : ComputableInPolyTime now enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z ↦ session (m z) (xs z) (now z) (j z)) enc encUnary := by
  unfold session
  fun_prop

@[fun_prop] theorem project_time {m : A → Nat} {xs : A → Word} {now : A → Nat} {key : A → Word}
    (hm : ComputableInPolyTime m enc encUnary)
    (hxs : ComputableInPolyTime xs enc encBits)
    (hnow : ComputableInPolyTime now enc encUnary)
    (hkey : ComputableInPolyTime key enc encBits) :
    ComputableInPolyTime (fun z ↦ project (m z) (xs z) (now z) (key z)) enc encUnary := by
  unfold project
  fun_prop

def amendFor (Q : Nat) (xs : Word) (now : Nat) (d : Word) : Word :=
  amend Q xs now (decide (kind d = 2))

theorem flag_value (idx : Stage.Index Q M) (cmd : Stage.Command M) :
    decide (kind (D1Port.decisionCode (idx.plan cmd)) = 2) = (idx.event cmd).isSome := by
  rw [← decision_eq]
  unfold Stage.Index.event
  cases idx.plan cmd with
  | ask b _ => cases b <;> simp [decision]
  | _ => simp [decision, deny]

theorem amendFor_value (idx : Stage.Index Q M) (q : Fin Q) (cmd : Stage.Command M) :
    amendFor Q (table idx.sent) q.val (D1Port.decisionCode (idx.plan cmd)) =
      table (idx.amend q cmd) := by
  rw [amendFor, flag_value, amend_value]
  rfl

theorem atNext (idx : Stage.Index Q M) (q : Fin Q) (cmd : Stage.Command M) :
    amendFor Q (table idx.sent) q.val (D1Port.decisionCode (idx.plan cmd)) =
      table (idx.next q cmd).sent :=
  amendFor_value idx q cmd

@[fun_prop] theorem amendFor_time {q : A → Nat} {xs : A → Word} {now : A → Nat} {d : A → Word}
    (hq : ComputableInPolyTime q enc encUnary)
    (hxs : ComputableInPolyTime xs enc encBits)
    (hnow : ComputableInPolyTime now enc encUnary)
    (hd : ComputableInPolyTime d enc encBits) :
    ComputableInPolyTime (fun z ↦ amendFor (q z) (xs z) (now z) (d z)) enc encBits := by
  unfold amendFor
  fun_prop

end Proofs.BeeKEM.Variants.C1.D1Logic.Lookup

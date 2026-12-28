module

public import Proofs.BeeKEM.PPT.Frontier.ArchiveKeys

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels
variable (B : Builder)

def inboxView (st : Word) (x : Nat) : Word :=
  if hasEvent st then get (inboxes (right st)) x else viewCode ∅

def reportWord (st : Word) (x : Nat) (held : Word) : Word :=
  if hasEvent st then
    let g := right st
    let v := get (inboxes g) x
    let t := if issuedRows g x = viewCode ∅ then absent else present (userTree B g x)
    localWord v (userCount g x) t (readHistory g v) held
  else localWord (viewCode ∅) 0 absent [] held

def blankWord (st : Word) (x : Nat) : Word := reportWord B st x []

variable (S : Setup P bits) (W : Wire P) (z Q : Nat)

theorem inboxView_value (s : Veil.Cache (User M) (P z)) (x : User M) :
    inboxView (maybeCode (groupCode W z Q) s) x.val =
      viewCode (s.elim ∅ fun g ↦ g.inbox x) := by
  rw [inboxView, hasEvent_code]
  cases s with
  | none => rfl
  | some g => simp only [Option.isSome_some, ite_true, maybeCode, present, right_pair,
      inboxes_user, Option.elim_some]

theorem reportWord_value (s : Veil.Cache (User M) (P z)) (x : User M)
    (ps : List ((P z).PK × (P z).SK)) (le : Public.boundary s ≤ Q+2) :
    reportWord B (maybeCode (groupCode W z Q) s) x.val (bookCode S W z ps) =
      snapshotCode S W z (Later.Meter.report s x ps) := by
  rw [reportWord, hasEvent_code]
  cases s with
  | none => rfl
  | some g =>
    change g.rank ≤ Q+2 at le
    simp only [Option.isSome_some, ite_true, maybeCode, present, right_pair, inboxes_user,
      issuedRows_value W z Q g x le, viewCode_eq_empty, userTree_value B W z Q g le x,
      userCount_value W z Q g x le, readHistory_value W z Q g le x, snapshotCode,
      Later.Meter.report, Option.elim_some, Option.bind_some]
    split <;> rfl

theorem blankWord_value (s : Veil.Cache (User M) (P z)) (x : User M)
    (le : Public.boundary s ≤ Q+2) :
    blankWord B (maybeCode (groupCode W z Q) s) x.val =
      snapshotCode S W z (Veil.blank s x) :=
  reportWord_value B S W z Q s x [] le

@[fun_prop] theorem inboxView_time {st : A → Word} {x : A → Nat}
    (hst : ComputableInPolyTime st enc encBits) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun arg ↦ inboxView (st arg) (x arg)) enc encBits := by
  exact (hasEvent_time hst).ite (get_time (inboxes_time (right_time hst)) hx) (.const _)

@[fun_prop] theorem reportWord_time {st held : A → Word} {x : A → Nat}
    (hst : ComputableInPolyTime st enc encBits) (hx : ComputableInPolyTime x enc encUnary)
    (hheld : ComputableInPolyTime held enc encBits) :
    ComputableInPolyTime (fun arg ↦ reportWord B (st arg) (x arg) (held arg)) enc encBits := by
  have g := right_time hst
  have v := get_time (inboxes_time g) hx
  have t := ((issuedRows_time g hx).decide_eq' (.const (viewCode ∅))).ite_decide
    (.const absent) (present_time (userTree_time B g hx))
  exact (hasEvent_time hst).ite
    (localWord_time v (userCount_time g hx) t (readHistory_time g v) hheld)
    (localWord_time (.const _) (.const 0) (.const absent) (.const []) hheld)

@[fun_prop] theorem blankWord_time {st : A → Word} {x : A → Nat}
    (hst : ComputableInPolyTime st enc encBits) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun arg ↦ blankWord B (st arg) (x arg)) enc encBits := reportWord_time B hst hx (.const [])

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

module

public import Proofs.BeeKEM.PPT.Frontier.BeaconBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Beacon

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Inspect

def stops (x : Nat) (e : Word) : Bool :=
  if qTag e = 3 then !decide (qOp e = 0)
  else decide (qTag e = 5 ∧ qWho e = x)

def seen (x : Nat) (qs : List Word) : Bool :=
  decide (qTag ((qs.find? (stops x)).getD blankEvent) = 5)

def freeCode (M : Nat) (tr : Word) : Word :=
  bitTab (M+1) fun x ↦ !seen x (list (left (right tr)))

private theorem seen_cons (x : Nat) (e : Word) (qs : List Word) :
    seen x (e :: qs) = if stops x e then decide (qTag e = 5) else seen x qs := by
  unfold seen
  rw [List.find?_cons]
  cases stops x e <;> rfl

private theorem seen_iff {M : Nat} (x : User M) (qs : List (Query (User M))) :
    seen x.val (qs.map queryCode) = true ↔
      ∃ s, Query.compromise x s ∈ qs.takeWhile Before.quiet := by
  induction qs with
  | nil => simp [seen,qTag,blankEvent,left_pair]
  | cons e qs ih =>
    cases e <;> simp [seen_cons,stops,qTag,qOp,qSeen,qWho,queryCode,left_pair,right_pair,
      List.takeWhile_cons,Before.quiet,Fin.val_inj,ih]
    simp [exists_or,eq_comm]

theorem free_value {M Q : Nat} (t : Transcript (User M)) :
    freeCode M (reportCode Q t) = List.ofFn (free t) := by
  rw [freeCode,reportCode,right_pair,left_pair,list_logCode]
  apply bitTab_value
  intro x
  rw [Bool.eq_iff_iff,Bool.not_eq_true',← Bool.not_eq_true,seen_iff,free_iff]
  rfl

@[fun_prop] theorem free_time {A : Type} {enc : A ↪ Word} {m : A → Nat} {tr : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (ht : ComputableInPolyTime tr enc encBits) :
    ComputableInPolyTime (fun a ↦ freeCode (m a) (tr a)) enc encBits := by
  have arg := ComputableInPolyTime.fst enc encUnary
  have x := ComputableInPolyTime.snd enc encUnary
  have qs := (Decoder.list Decoder.bits).computableInPolyTime.comp
    (left_time (right_time (ht.comp arg)))
  have u := ComputableInPolyTime.fst encUnary encBits
  have e := ComputableInPolyTime.snd encUnary encBits
  have tag := qTag_time e
  have test := (tag.decide_eq' (.const 3)).ite_decide
    (bool_not.comp ((qOp_time e).decide_eq' (.const 0)))
    (decide_and (tag.decide_eq' (.const 5)) ((qWho_time e).decide_eq' u))
  have found := optionGetDWithInput (findWith test x qs) (.const blankEvent)
  unfold freeCode
  refine bitTab_time (unary_add' hm (.const 1)) ?_
  exact bool_not.comp ((qTag_time found).decide_eq' (.const 5))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Beacon

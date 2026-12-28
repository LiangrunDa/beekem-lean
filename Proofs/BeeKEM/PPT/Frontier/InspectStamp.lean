module

public import Proofs.BeeKEM.PPT.Frontier.InspectEvent
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

section Fold

variable {B : Type} {v : B ↪ Word}

theorem member_length {l : List B} {i : B} (v : B ↪ Word) (hi : i ∈ l) :
    (v i).length ≤ (encList v l).length := by
  refine le_trans ?_ (length_encList_sublist v (List.singleton_sublist.mpr hi))
  simp only [Cslib.Encoding.length_encList, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_singleton]
  omega

def SmallStep (v : B ↪ Word) (f : Nat → B → Nat) : Prop :=
  ∀ k i, f k i ≤ max k ((v i).length + 2)

theorem fold_bound {f : Nat → B → Nat} (hf : SmallStep v f) (l : List B) (init : Nat) :
    l.foldl f init ≤ max init ((encList v l).length + 2) := by
  induction l generalizing init with
  | nil => exact le_max_left _ _
  | cons i l ih =>
    rw [List.foldl_cons]
    refine (ih _).trans (max_le ((hf _ _).trans (max_le_max le_rfl ?_)) ?_)
    · exact Nat.add_le_add_right (member_length v (List.mem_cons_self ..)) 2
    · exact le_trans (Nat.add_le_add_right
        (length_encList_sublist v (List.sublist_cons_of_sublist _ (List.Sublist.refl _))) 2)
        (le_max_right _ _)

@[fun_prop] theorem fold_bound_time {l : A → List B} {init : A → Nat} {f : A → Nat → B → Nat}
    (hl : ComputableInPolyTime l enc (encList v)) (hi : ComputableInPolyTime init enc encUnary)
    (hf : ComputableInPolyTime (fun x : (A × Nat) × B ↦ f x.1.1 x.1.2 x.2)
      (encProd (encProd enc encUnary) v) encUnary) (small : ∀ a, SmallStep v (f a)) :
    ComputableInPolyTime (fun x ↦ (l x).foldl (f x) (init x)) enc encUnary := by
  refine foldlWith (step := f) id' hl hi hf
    ((hi.polyBounded_length.add hl.polyBounded_length).add (.const 2)) ?_
  intro a i _
  have h := fold_bound (small a) ((l a).take i) (init a)
  have sub := length_encList_sublist v (List.take_sublist i (l a))
  simp only [encUnary_apply, List.length_replicate]
  exact h.trans (max_le (by omega) (by omega))

end Fold

def stampPass (log : Word) (x prev : Nat) (ids : List Nat) : Nat :=
  ids.foldl (stampPush log x) prev

def stampBatch (log : Word) (x prev : Nat) (ids : List Nat) : Nat :=
  if stampDeleted log x ids then 0 else stampPass log x prev ids

def stampTrace (log : Word) (x prev : Nat) (rows : List (List Nat)) : Nat :=
  rows.foldl (stampBatch log x) prev

def readStamp (dg log : Word) (c x : Nat) : Nat :=
  stampTrace log x (startStamp dg log c x) (batches dg (get dg c))

def sourceCode : Option (Option Nat) → Nat
  | none => 0
  | some none => 1
  | some (some i) => i+2

theorem sourceCode_injective : Function.Injective sourceCode := by
  rintro (_|(_|i)) (_|(_|j)) <;> simp [sourceCode]

def readSource (dg log : Word) (c x : Nat) : Nat :=
  let n := readStamp dg log c x
  if n = 0 then 0
  else if 2 ≤ n ∧ qTag (readEvent log (n-2)) = 3 then n else 1

section Correct

variable (qs : List (Query (User M))) (x : User M)

theorem stampPass_value (z : Roster.Tags (User M)) (ids : List Nat) :
    stampPass (logCode qs) x.val (stampCode (z x)) ids = stampCode (Roster.pass qs z ids x) := by
  unfold stampPass Roster.pass
  induction ids generalizing z with
  | nil => rfl
  | cons i ids ih =>
    rw [List.foldl_cons, List.foldl_cons, stampPush_value, ih]

theorem stampBatch_value (z : Roster.Tags (User M)) (ids : List Nat) :
    stampBatch (logCode qs) x.val (stampCode (z x)) ids = stampCode (Roster.batch qs z ids x) := by
  simp only [stampBatch, stampDeleted_value, stampPass_value, Roster.batch]
  split <;> rfl

theorem stampTrace_value (g : DAG) (c : Nat) (s : View) :
    stampTrace (logCode qs) x.val (stampCode (Roster.start g qs c x)) (batchList g s) =
      stampCode (Roster.replay g qs c s x) := by
  unfold stampTrace
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · rw [Roster.replay, dite_eq_left hs, batchList_step g hs, List.foldl_append, ih _ (g.prior_lt hs), List.foldl_cons,
        List.foldl_nil, stampBatch_value]
    · rw [Roster.replay, dite_eq_right hs, batchList, dite_eq_right hs, List.foldl_nil]

theorem readStamp_value (h : DagBound Q g) (c : Nat) :
    readStamp (dagCode Q g) (logCode qs) c x.val = stampCode (Roster.stamp g qs c x) := by
  have bound (i : Nat) (hi : i ∈ g.past c) : i < Q+2 := by
    by_cases hc : c < Q + 2
    · exact (g.ranked hi).trans hc
    · rw [h c (Nat.le_of_not_gt hc)] at hi
      contradiction
  rw [readStamp, startStamp_value h, get_dagCode h, batches_value g _ bound,
    stampTrace_value, Roster.stamp]

theorem readSource_value (h : DagBound Q g) (c : Nat) :
    readSource (dagCode Q g) (logCode qs) c x.val = sourceCode (Roster.source g qs c x) := by
  simp only [readSource, readStamp_value qs x h, readEvent_value, Roster.source]
  cases Roster.stamp g qs c x with
  | none => rfl
  | some n =>
    cases n with
    | zero => rfl
    | succ i =>
      simp only [stampCode, Nat.succ_ne_zero, ite_false, Option.map_some,
        Roster.entry]
      simp only [show i+1+1-2 = i by omega, and_iff_right (show 2 ≤ i+1+1 by omega)]
      cases Roster.eventAt qs i with
      | none => rfl
      | some e => cases e <;> rfl

end Correct

theorem stampPush_small (log : Word) (x : Nat) : SmallStep encUnary (stampPush log x) := by
  intro k i
  simp only [stampPush, pushes, encUnary_apply, List.length_replicate]
  split_ifs <;> omega

theorem stampBatch_small (log : Word) (x : Nat) :
    SmallStep (encList encUnary) (stampBatch log x) := by
  intro k ids
  rw [stampBatch]
  split
  · exact Nat.zero_le _
  · exact fold_bound (stampPush_small log x) ids k

section Time

variable {log dg : A → Word} {x prev c : A → Nat} {ids : A → List Nat}
  {rows : A → List (List Nat)}

@[fun_prop] theorem stampPass_time (hl : ComputableInPolyTime log enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) (hp : ComputableInPolyTime prev enc encUnary)
    (hi : ComputableInPolyTime ids enc (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ stampPass (log a) (x a) (prev a) (ids a)) enc encUnary := by
  have a := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have root := (ComputableInPolyTime.fst enc encUnary).comp a
  have k := (ComputableInPolyTime.snd enc encUnary).comp a
  have i := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  exact fold_bound_time (f := fun a ↦ stampPush (log a) (x a)) hi hp
    (stampPush_time (hl.comp root) (hx.comp root) k i) (fun _ ↦ stampPush_small _ _)

@[fun_prop] theorem stampBatch_time (hl : ComputableInPolyTime log enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) (hp : ComputableInPolyTime prev enc encUnary)
    (hi : ComputableInPolyTime ids enc (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ stampBatch (log a) (x a) (prev a) (ids a)) enc encUnary :=
  (stampDeleted_time hl hx hi).ite (.const 0) (stampPass_time hl hx hp hi)

@[fun_prop] theorem stampTrace_time (hl : ComputableInPolyTime log enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) (hp : ComputableInPolyTime prev enc encUnary)
    (hr : ComputableInPolyTime rows enc (encList (encList encUnary))) :
    ComputableInPolyTime (fun a ↦ stampTrace (log a) (x a) (prev a) (rows a)) enc encUnary := by
  have a := ComputableInPolyTime.fst (encProd enc encUnary) (encList encUnary)
  have root := (ComputableInPolyTime.fst enc encUnary).comp a
  have k := (ComputableInPolyTime.snd enc encUnary).comp a
  have ids := ComputableInPolyTime.snd (encProd enc encUnary) (encList encUnary)
  exact fold_bound_time (f := fun a ↦ stampBatch (log a) (x a)) hr hp
    (stampBatch_time (hl.comp root) (hx.comp root) k ids) (fun _ ↦ stampBatch_small _ _)

@[fun_prop] theorem readStamp_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (hc : ComputableInPolyTime c enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ readStamp (dg a) (log a) (c a) (x a)) enc encUnary :=
  stampTrace_time hl hx (startStamp_time hd hl hc hx) (batches_time hd (get_time hd hc))

@[fun_prop] theorem readSource_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (hc : ComputableInPolyTime c enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ readSource (dg a) (log a) (c a) (x a)) enc encUnary := by
  have n := readStamp_time hd hl hc hx
  have event := readEvent_time hl (unary_sub' n (.const 2))
  have ok := decide_and (unary_le' (.const 2) n) ((qTag_time event).decide_eq' (.const 3))
  exact (n.decide_eq' (.const 0)).ite_decide (.const 0) (ok.ite_decide n (.const 1))

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

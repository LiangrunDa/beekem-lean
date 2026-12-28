module

public import Proofs.BeeKEM.PPT.Frontier.InspectMirrorDigits
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

open Phase.Traffic

variable {d : Nat}

def mirInit (m q d j x : Nat) : Bool :=
  Bands.Mirror.toggle (reversed m q d j) (allBelow d fun l ↦
    let p := page m q d j l
    implies (decide (p.1.1 = x)) (decide (p.1.2 = 0)))

def allowed (m q d j : Nat) (log : Word) (i : Nat) : Bool :=
  allBelow d fun l ↦
    let p := page m q d j l
    implies (hasUpgrade log p.1.1 (i+1))
      (implies (decide (p.2.1 ≤ i+1)) (!decide (i+1 ≤ p.2.2)))

def mirAt (m q d j : Nat) (log : Word) (i : Nat) : Bool :=
  Bands.Mirror.toggle (reversed m q d j) (allowed m q d j log i)

def mirCandidate (m q d j : Nat) (log : Word) : MaskCode :=
  (bitTab (m+1) (mirInit m q d j),bitTab (q+1) (mirAt m q d j log))

theorem mirInit_value (j : Bands.Mirror.Index M Q d) (x : User M) :
    mirInit M Q d j.val x.val = (Bands.Mirror.basis M Q d).initial j x := by
  rw [mirInit, reversed_value]
  apply congrArg (Bands.Mirror.toggle (Bands.Mirror.forward j))
  change allBelow d _ = Bands.kept (Bands.Mirror.readBook j) x
  rw [Bool.eq_iff_iff]
  simp only [allBelow_iff, page_value, implies_iff, decide_eq_true_eq, Bands.kept,
    List.all_eq_true, List.mem_finRange, forall_true_left, Fin.ext_iff, Fin.val_zero]

theorem allowed_value (j : Bands.Mirror.Index M Q d) (t : Transcript (User M))
    (ok : Phase.Learning.Replayed t) (i : Wide.Slot Q) :
    allowed M Q d j.val (logCode t.log) i.val = (Bands.plain t (Bands.Mirror.readBook j)).row i := by
  rw [Bool.eq_iff_iff, Bands.plain_row _ ok.serial]
  simp only [allowed, allBelow_iff, page_value, implies_iff, hasUpgrade_iff, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, decide_eq_true_eq]

theorem mirAt_value (j : Bands.Mirror.Index M Q d) (t : Transcript (User M))
    (ok : Phase.Learning.Replayed t) (i : Wide.Slot Q) :
    mirAt M Q d j.val (logCode t.log) i.val = (Bands.Mirror.candidate t j).row i := by
  rw [mirAt, reversed_value, allowed_value j t ok, Bands.Mirror.candidate_eq]
  cases Bands.Mirror.forward j <;> rfl

theorem mirCandidate_value (j : Bands.Mirror.Index M Q d) (t : Transcript (User M))
    (ok : Phase.Learning.Replayed t) :
    mirCandidate M Q d j.val (logCode t.log) = maskBits (Bands.Mirror.candidate t j) :=
  Prod.ext (bitTab_value (mirInit_value j)) (bitTab_value (mirAt_value j t ok))

section Time

variable {m q j i : A → Nat} {log : A → Word}

@[fun_prop] theorem toggle_time {u v : A → Bool} (hu : ComputableInPolyTime u enc encBool)
    (hv : ComputableInPolyTime v enc encBool) :
    ComputableInPolyTime (fun a ↦ Bands.Mirror.toggle (u a) (v a)) enc encBool :=
  hu.ite (bool_not.comp hv) hv

@[fun_prop] theorem mirInit_time (d : Nat) (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ mirInit (m a) (q a) d (j a) (i a)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have l := ComputableInPolyTime.snd enc encUnary
  have p := page_time d (hm.comp par) (hq.comp par) (hj.comp par) l
  unfold mirInit
  refine toggle_time (reversed_time d hm hq hj) (allBelow_time (.const d) ?_)
  exact implies_time (p.fst'.fst'.decide_eq' (hi.comp par)) (p.fst'.snd'.decide_eq' (.const 0))

@[fun_prop] theorem allowed_time (d : Nat) (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hl : ComputableInPolyTime log enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ allowed (m a) (q a) d (j a) (log a) (i a)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have l := ComputableInPolyTime.snd enc encUnary
  have p := page_time d (hm.comp par) (hq.comp par) (hj.comp par) l
  have t := unary_add' (hi.comp par) (.const 1)
  unfold allowed
  refine allBelow_time (.const d) ?_
  exact implies_time (hasUpgrade_time (hl.comp par) p.fst'.fst' t)
    (implies_time (unary_le' p.snd'.fst' t) (bool_not.comp (unary_le' t p.snd'.snd')))

@[fun_prop] theorem mirAt_time (d : Nat) (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hl : ComputableInPolyTime log enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ mirAt (m a) (q a) d (j a) (log a) (i a)) enc encBool :=
  toggle_time (reversed_time d hm hq hj) (allowed_time d hm hq hj hl hi)

@[fun_prop] theorem mirCandidate_time (d : Nat) (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hl : ComputableInPolyTime log enc encBits) :
    ComputableInPolyTime (fun a ↦ mirCandidate (m a) (q a) d (j a) (log a)) enc maskEncoding := by
  have par := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  unfold mirCandidate
  exact (bitTab_time (unary_add' hm (.const 1))
    (mirInit_time d (hm.comp par) (hq.comp par) (hj.comp par) i)).prod
    (bitTab_time (unary_add' hq (.const 1))
      (mirAt_time d (hm.comp par) (hq.comp par) (hj.comp par) (hl.comp par) i))

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

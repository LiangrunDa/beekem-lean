module

public import Proofs.BeeKEM.PPT.Frontier.InspectWallet
public import Proofs.BeeKEM.PPT.Frontier.InspectStamp
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

def inEvent (dg : Word) (i c : Nat) : Bool := decide (i = c) || inPast dg i c

def hasEntered (log v : Word) (x : Nat) : Bool :=
  hasCreate log x || (viewRead v).any (hasJoin log x)

def hasRenewed (log v : Word) (x : Nat) : Bool :=
  (viewRead v).any fun i ↦ afterJoins log v x i && hasUpgrade log x i

def lastRotation (dg log : Word) (c x i : Nat) : Bool :=
  inEvent dg i c && allUpdate log fun y j ↦
    implies (decide (x = y)) (implies (inEvent dg j c) (decide (j ≤ i)))

def usesInitial (m : Nat) (dg log : Word) (c x : Nat) : Bool :=
  (someBelow (m+1) fun a ↦
    hasUpgrade log a c && (decide (x ≠ a) &&
      (hasEntered log (get dg c) x && !hasRenewed log (get dg c) x))) &&
    decide (readSource dg log c x = sourceCode (some none))

def usesRow (m : Nat) (dg log : Word) (c i : Nat) : Bool :=
  someBelow (m+1) fun a ↦ someBelow (m+1) fun b ↦
    hasUpgrade log a c && (decide (b ≠ a) && (inPast dg i c && (hasUpgrade log b i &&
      (lastRotation dg log c b i && decide (readSource dg log c b = sourceCode (some (some i)))))))

def rosterAt (m q : Nat) (dg log : Word) (a : MaskCode) (i : Nat) : Bool :=
  implies (readBit a.2 i)
    ((allBelow (m+1) fun x ↦ implies (usesInitial m dg log (i+1) x) (readBit a.1 x)) &&
      allBelow (q+1) fun j ↦ implies (usesRow m dg log (i+1) (j+1)) (readBit a.2 j))

def rosterOK (m q : Nat) (dg log : Word) (a : MaskCode) : Bool :=
  allBelow (q+1) (rosterAt m q dg log a)

section Correct
variable (qs : List (Query (User M))) (s : View) (x : User M)

theorem inEvent_iff (h : DagBound Q g) (i c : Nat) :
    inEvent (dagCode Q g) i c = true ↔ i ∈ g.atEvent c := by
  rw [inEvent, Bool.or_eq_true, decide_eq_true_eq, inPast_iff h, DAG.atEvent, Finset.mem_insert]

theorem hasEntered_iff : hasEntered (logCode qs) (viewCode s) x.val = true ↔ Entered qs s x := by
  simp only [hasEntered, Bool.or_eq_true, hasCreate_iff, viewRead_value, List.any_eq_true,
    Finset.mem_sort, hasJoin_iff, Entered]

theorem hasRenewed_iff : hasRenewed (logCode qs) (viewCode s) x.val = true ↔ Renewed qs s x := by
  simp only [hasRenewed, viewRead_value, List.any_eq_true, Finset.mem_sort, Bool.and_eq_true,
    afterJoins_iff, hasUpgrade_iff, Renewed]
  constructor
  · rintro ⟨i,mem,after,up⟩
    have pos := (Nat.zero_le _).trans_lt after
    exact ⟨i,mem,pos,up,(Scan.lastAdd_lt pos).mp after⟩
  · rintro ⟨i,mem,pos,up,after⟩
    exact ⟨i,mem,(Scan.lastAdd_lt pos).mpr after,up⟩

theorem lastRotation_iff (h : DagBound Q g) (c i : Nat) :
    lastRotation (dagCode Q g) (logCode qs) c x.val i = true ↔
      Archive.LastRotation g qs c x i := by
  simp only [lastRotation, Bool.and_eq_true, inEvent_iff h, allUpdate_iff, implies_iff,
    decide_eq_true_eq, Fin.val_inj, Archive.LastRotation]
  exact ⟨fun ⟨mem,check⟩ ↦ ⟨mem,fun j hj up ↦ check x j up rfl hj⟩,
    fun ⟨mem,check⟩ ↦ ⟨mem,fun _ j up eq hj ↦ check j hj (eq.symm ▸ up)⟩⟩

theorem usesInitial_iff (h : DagBound Q g) (i : Wide.Slot Q) :
    usesInitial M (dagCode Q g) (logCode qs) (i.val+1) x.val = true ↔
      RosterInitial g qs i x := by
  simp only [usesInitial, Bool.and_eq_true, someBelow_iff, hasUpgrade_iff, decide_eq_true_eq,
    ne_eq, Fin.val_inj, get_dagCode h, hasEntered_iff, Bool.not_eq_true', Bool.eq_false_iff, hasRenewed_iff,
    readSource_value qs x h, sourceCode_injective.eq_iff, RosterInitial, RequiresInitial]

theorem usesRow_iff (h : DagBound Q g) (i j : Wide.Slot Q) :
    usesRow M (dagCode Q g) (logCode qs) (i.val+1) (j.val+1) = true ↔ RosterRow g qs i j := by
  simp only [usesRow, someBelow_iff, Bool.and_eq_true, hasUpgrade_iff, decide_eq_true_eq, ne_eq,
    Fin.val_inj, inPast_iff h, lastRotation_iff qs _ h, readSource_value qs _ h,
    sourceCode_injective.eq_iff, RosterRow]

theorem rosterOK_iff (h : DagBound Q g) (R : Mask M Q) :
    rosterOK M Q (dagCode Q g) (logCode qs) (maskBits R) = true ↔ R.Rostered g qs := by
  simp only [rosterOK, allBelow_iff, rosterAt, implies_iff, maskBits, readBit_ofFn,
    Bool.and_eq_true, usesInitial_iff qs _ h, usesRow_iff qs h, Mask.Rostered]

end Correct

section Time
variable {log dg v : A → Word} {m q x i c : A → Nat} {a : A → MaskCode}

@[fun_prop] theorem inEvent_time (hd : ComputableInPolyTime dg enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a ↦ inEvent (dg a) (i a) (c a)) enc encBool :=
  bool_or' (hi.decide_eq' hc) (inPast_time hd hi hc)

@[fun_prop] theorem hasEntered_time (hl : ComputableInPolyTime log enc encBits)
    (hv : ComputableInPolyTime v enc encBits) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ hasEntered (log a) (v a) (x a)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact bool_or' (hasCreate_time hl hx)
    (anyWith (hasJoin_time (hl.comp par) (hx.comp par) j) id' (viewRead_time hv))

@[fun_prop] theorem hasRenewed_time (hl : ComputableInPolyTime log enc encBits)
    (hv : ComputableInPolyTime v enc encBits) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ hasRenewed (log a) (v a) (x a)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have after := afterJoins_time (hl.comp par) (hv.comp par) (hx.comp par) j
  have present := hasUpgrade_time (hl.comp par) (hx.comp par) j
  exact anyWith (bool_and' after present) id' (viewRead_time hv)

@[fun_prop] theorem lastRotation_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (hc : ComputableInPolyTime c enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ lastRotation (dg a) (log a) (c a) (x a) (i a)) enc encBool := by
  unfold lastRotation
  refine bool_and' (inEvent_time hd hi hc) (allUpdate_time hl ?_)
  have par := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have root := (ComputableInPolyTime.fst enc encUnary).comp par
  have y := (ComputableInPolyTime.snd enc encUnary).comp par
  have j := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  exact implies_time ((hx.comp root).decide_eq' y)
    (implies_time (inEvent_time (hd.comp root) j (hc.comp root)) (unary_le' j (hi.comp root)))

@[fun_prop] theorem usesInitial_time (hm : ComputableInPolyTime m enc encUnary)
    (hd : ComputableInPolyTime dg enc encBits) (hl : ComputableInPolyTime log enc encBits)
    (hc : ComputableInPolyTime c enc encUnary) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ usesInitial (m a) (dg a) (log a) (c a) (x a)) enc encBool := by
  unfold usesInitial
  refine bool_and' (someBelow_time (unary_add' hm (.const 1)) ?_)
    ((readSource_time hd hl hc hx).decide_eq' (.const (sourceCode (some none))))
  have par := ComputableInPolyTime.fst enc encUnary
  have a := ComputableInPolyTime.snd enc encUnary
  have live := hasEntered_time hl (get_time hd hc) hx
  have rot := hasRenewed_time hl (get_time hd hc) hx
  exact bool_and' (hasUpgrade_time (hl.comp par) a (hc.comp par))
    (bool_and' ((hx.comp par).decide_ne a) (bool_and' (live.comp par) (bool_not.comp (rot.comp par))))

@[fun_prop] theorem usesRow_time (hm : ComputableInPolyTime m enc encUnary)
    (hd : ComputableInPolyTime dg enc encBits) (hl : ComputableInPolyTime log enc encBits)
    (hc : ComputableInPolyTime c enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ usesRow (m a) (dg a) (log a) (c a) (i a)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have pair := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have root := par.comp pair
  have a := (ComputableInPolyTime.snd enc encUnary).comp pair
  have b := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  have cnt := unary_add' hm (.const 1)
  unfold usesRow
  refine someBelow_time cnt (someBelow_time (cnt.comp par) ?_)
  have d := hd.comp root
  have z := hl.comp root
  have t := hc.comp root
  have j := hi.comp root
  have eq := (readSource_time d z t b).decide_eq' (unary_add' j (.const 2))
  exact bool_and' (hasUpgrade_time z a t) (bool_and' (b.decide_ne a)
    (bool_and' (inPast_time d j t) (bool_and' (hasUpgrade_time z b j)
      (bool_and' (lastRotation_time d z t b j) eq))))

@[fun_prop] theorem rosterAt_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (ha : ComputableInPolyTime a enc maskEncoding)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun t ↦ rosterAt (m t) (q t) (dg t) (log t) (a t) (i t)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have d := hd.comp par
  have l := hl.comp par
  have m' := hm.comp par
  have c := unary_add' (hi.comp par) (.const 1)
  unfold rosterAt
  refine implies_time (readBit_time.comp (ha.snd'.prod hi)) (bool_and'
    (allBelow_time (unary_add' hm (.const 1)) ?_) (allBelow_time (unary_add' hq (.const 1)) ?_))
  · exact implies_time (usesInitial_time m' d l c j) (readBit_time.comp ((ha.fst'.comp par).prod j))
  · exact implies_time (usesRow_time m' d l c (unary_add' j (.const 1)))
      (readBit_time.comp ((ha.snd'.comp par).prod j))

@[fun_prop] theorem rosterOK_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (ha : ComputableInPolyTime a enc maskEncoding) :
    ComputableInPolyTime (fun t ↦ rosterOK (m t) (q t) (dg t) (log t) (a t)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  unfold rosterOK
  exact allBelow_time (unary_add' hq (.const 1))
    (rosterAt_time (hm.comp par) (hq.comp par) (hd.comp par) (hl.comp par) (ha.comp par) i)

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

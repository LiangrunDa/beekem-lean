module

public import Proofs.BeeKEM.PPT.Frontier.InspectChain
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

def concurrent (dg : Word) (c i : Nat) : Bool :=
  decide (c ≠ i) && (!inPast dg c i && !inPast dg i c)

def testPCS (dg log : Word) (c x o : Nat) : Bool :=
  someUpdate log fun u i ↦ decide (x = u) && (inPast dg o i && inEvent dg i c)

def testPair (dg log : Word) (k c x o : Nat) : Bool :=
  pathTest dg log k x o (inPast dg c) ||
    (testPCS dg log c x o || (pathTest dg log k x o (concurrent dg c) && concurrent dg c o))

def isUpdate (log : Word) (i : Nat) : Bool := someUpdate log fun _ j ↦ decide (j = i)

def maximal (dg log v : Word) (t o : Nat) : Bool :=
  inView v o && (inEvent dg o t && (isUpdate log o && (viewRead v).all fun j ↦
    implies (inEvent dg j t) (implies (isUpdate log j) (!inPast dg o j))))

def isHead (dg v : Word) (t : Nat) : Bool := (viewRead v).all fun j ↦ !inPast dg t j

def relevant (dg log v : Word) (o : Nat) : Bool :=
  (viewRead v).any fun t ↦ isHead dg v t && maximal dg log v t o

section Correct
variable (qs : List (Query (User M))) (s : View) (x : User M)

theorem concurrent_iff (h : DagBound Q g) (c i : Nat) :
    concurrent (dagCode Q g) c i = true ↔ Concurrent g c i := by
  simp only [concurrent, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, inPast_iff h, Concurrent]

theorem testPCS_iff (h : DagBound Q g) (c o : Nat) :
    testPCS (dagCode Q g) (logCode qs) c x.val o = true ↔ PCS g qs c x o := by
  simp only [testPCS, someUpdate_iff, Bool.and_eq_true, decide_eq_true_eq, Fin.val_inj,
    inPast_iff h, inEvent_iff h, PCS]
  constructor
  · rintro ⟨u,i,up,rfl,old,mem⟩
    exact ⟨i,up,old,mem⟩
  · rintro ⟨i,up,old,mem⟩
    exact ⟨x,i,up,rfl,old,mem⟩

theorem testPair_iff (h : DagBound Q g) (k c o : Nat) :
    testPair (dagCode Q g) (logCode qs) k c x.val o = true ↔
      FSU g k qs c x o ∨ PCS g qs c x o ∨ CFS g k qs c x o := by
  simp only [testPair, Bool.or_eq_true, Bool.and_eq_true, pathTest_iff qs x h,
    testPCS_iff qs x h, concurrent_iff h, inPast_iff h, FSU, CFS]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨⟨pos,f,chain,start,stop⟩,apart⟩
    exact ⟨pos,f,chain,stop,start,apart⟩
  · rintro ⟨pos,f,chain,stop,start,apart⟩
    exact ⟨⟨pos,f,chain,start,stop⟩,apart⟩

theorem isUpdate_iff (i : Nat) :
    isUpdate (logCode qs) i = true ↔ IsUpdate qs i := by
  simp [isUpdate, someUpdate_iff, IsUpdate]

theorem maximal_iff (h : DagBound Q g) (t o : Nat) :
    maximal (dagCode Q g) (logCode qs) (viewCode s) t o = true ↔ LatestAt g qs s t o := by
  simp only [maximal, Bool.and_eq_true, inView_iff, inEvent_iff h, isUpdate_iff, viewRead_value,
    List.all_eq_true, Finset.mem_sort, implies_iff, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, inPast_iff h, LatestAt]

theorem isHead_iff (h : DagBound Q g) (t : Nat) :
    isHead (dagCode Q g) (viewCode s) t = true ↔ ∀ j ∈ s, t ∉ g.past j := by
  simp only [isHead, viewRead_value, List.all_eq_true, Finset.mem_sort, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, inPast_iff h]

theorem relevant_iff (h : DagBound Q g) (o : Nat) :
    relevant (dagCode Q g) (logCode qs) (viewCode s) o = true ↔ o ∈ ctou g qs s := by
  simp only [relevant, viewRead_value, List.any_eq_true, Bool.and_eq_true, Finset.mem_sort,
    isHead_iff s h, maximal_iff qs s h, ctou, Set.mem_ofPred_eq, Head, and_assoc]

end Correct

section Time

variable {dg log v : A → Word} {k x c i t o : A → Nat}

@[fun_prop] theorem concurrent_time (hd : ComputableInPolyTime dg enc encBits)
    (hc : ComputableInPolyTime c enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ concurrent (dg a) (c a) (i a)) enc encBool :=
  bool_and' (hc.decide_ne hi) (bool_and' (bool_not.comp (inPast_time hd hc hi))
    (bool_not.comp (inPast_time hd hi hc)))

@[fun_prop] theorem testPCS_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (hc : ComputableInPolyTime c enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) (ho : ComputableInPolyTime o enc encUnary) :
    ComputableInPolyTime (fun a ↦ testPCS (dg a) (log a) (c a) (x a) (o a)) enc encBool := by
  have par := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have root := (ComputableInPolyTime.fst enc encUnary).comp par
  have u := (ComputableInPolyTime.snd enc encUnary).comp par
  have i := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  unfold testPCS
  exact someUpdate_time hl (bool_and' ((hx.comp root).decide_eq' u)
    (bool_and' (inPast_time (hd.comp root) (ho.comp root) i)
      (inEvent_time (hd.comp root) i (hc.comp root))))

@[fun_prop] theorem testPair_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (hk : ComputableInPolyTime k enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hx : ComputableInPolyTime x enc encUnary)
    (ho : ComputableInPolyTime o enc encUnary) :
    ComputableInPolyTime (fun a ↦ testPair (dg a) (log a) (k a) (c a) (x a) (o a))
      enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have past := inPast_time (hd.comp par) (hc.comp par) j
  have apart := concurrent_time (hd.comp par) (hc.comp par) j
  unfold testPair
  exact bool_or' (pathTest_time hd hl hk hx ho past)
    (bool_or' (testPCS_time hd hl hc hx ho)
      (bool_and' (pathTest_time hd hl hk hx ho apart) (concurrent_time hd hc ho)))

@[fun_prop] theorem isUpdate_time (hl : ComputableInPolyTime log enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ isUpdate (log a) (i a)) enc encBool := by
  have par := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have root := (ComputableInPolyTime.fst enc encUnary).comp par
  have j := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  unfold isUpdate
  exact someUpdate_time hl (j.decide_eq' (hi.comp root))

@[fun_prop] theorem maximal_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (hv : ComputableInPolyTime v enc encBits)
    (ht : ComputableInPolyTime t enc encUnary) (ho : ComputableInPolyTime o enc encUnary) :
    ComputableInPolyTime (fun a ↦ maximal (dg a) (log a) (v a) (t a) (o a)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have hit := inEvent_time (hd.comp par) j (ht.comp par)
  have up := isUpdate_time (hl.comp par) j
  have old := inPast_time (hd.comp par) (ho.comp par) j
  have scan := allWith (implies_time hit (implies_time up (bool_not.comp old))) id' (viewRead_time hv)
  exact bool_and' (inView_time hv ho)
    (bool_and' (inEvent_time hd ho ht) (bool_and' (isUpdate_time hl ho) scan))

@[fun_prop] theorem isHead_time (hd : ComputableInPolyTime dg enc encBits)
    (hv : ComputableInPolyTime v enc encBits) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a ↦ isHead (dg a) (v a) (t a)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact allWith (bool_not.comp (inPast_time (hd.comp par) (ht.comp par) j)) id' (viewRead_time hv)

@[fun_prop] theorem relevant_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (hv : ComputableInPolyTime v enc encBits)
    (ho : ComputableInPolyTime o enc encUnary) :
    ComputableInPolyTime (fun a ↦ relevant (dg a) (log a) (v a) (o a)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have t := ComputableInPolyTime.snd enc encUnary
  have hit := isHead_time (hd.comp par) (hv.comp par) t
  have max := maximal_time (hd.comp par) (hl.comp par) (hv.comp par) t (ho.comp par)
  exact anyWith (bool_and' hit max) id' (viewRead_time hv)

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

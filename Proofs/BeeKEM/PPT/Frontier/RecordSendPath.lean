module

public import Proofs.BeeKEM.PPT.Frontier.RecordSendBound

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels TreeStack

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

def pathOp (M Q h j u : Nat) (v l r : Word) : Word :=
  if left v = encUnary 3 then
    let goLeft := treeMember u (left l)
    let child := if goLeft then l else r
    let peers := treeResolve (if goLeft then left r else left l)
    extendTags M Q h j (treeDepth (left l)) (treeDepth (left child)) peers (right child)
  else []

def writePath (M Q h j u : Nat) (t : Word) : Word :=
  pair (keyTag M Q h j 0) (scan (pathOp M Q h j u) (scale M Q h * t.length) t)

theorem path_law (j : Wide.Slot Q) (u : User M) :
    Law (wire M Q h) 0 (pathOp M Q h j.val u.val) (pathTags j u) (fun _ ↦ True) where
  sub _ _ _ _ := ⟨trivial, trivial⟩
  empty := rfl
  tomb _ := rfl
  leaf _ _ := rfl
  node l r vs _ := by
    simp only [pathOp, TreeStack.branch, left_pair, ite_true, packed, treeMember_value, pathTags_node]
    cases l.key u <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      reduceCtorEq, ite_true, ite_false, left_pair, right_pair, treeDepth_value, treeResolve_value]

theorem writePath_value (j : Wide.Slot Q) (u : User M) (t : Tree (User M) (Scheme M Q h)) :
    writePath M Q h j.val u.val (treeCode (wire M Q h) 0 t) =
      patchCode (wire M Q h) 0 (t.plan (Header.keys _) u (HeaderLog.strip symbol j)).path := by
  have run := (path_law (h := h) j u).linear t trivial (scale M Q h) (fun a _ ↦ pathTags_size j u a)
  rw [writePath, run, keyTag_value j, patchCode, Tree.plan_personal]
  rfl

@[fun_prop] theorem writePath_time {M Q h j u : A → Nat} {t : A → Word}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime
      (fun x ↦ writePath (M x) (Q x) (h x) (j x) (u x) (t x)) enc encBits := by
  apply pair_time (keyTag_time hm hq hh hj (.const 0))
  apply scan_time (f := fun x ↦ pathOp (M x) (Q x) (h x) (j x) (u x))
    (unary_mul' (scale_time hm hq hh) (length_bits_comp ht)) ht
  intro B i g v l r hg hv hl hr
  have goLeft := treeMember_time (hu.comp hg) (left_time hl)
  have child := goLeft.ite hl hr
  have peers := treeResolve_time (goLeft.ite (left_time hr) (left_time hl))
  have layer := extendTags_time (hm.comp hg) (hq.comp hg) (hh.comp hg) (hj.comp hg)
    (treeDepth_time (left_time hl)) (treeDepth_time (left_time child)) peers (right_time child)
  exact ((left_time hv).decide_eq' (.const (encUnary 3))).ite_decide layer (.const [])

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records

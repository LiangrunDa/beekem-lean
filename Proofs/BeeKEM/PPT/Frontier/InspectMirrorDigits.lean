module

public import Proofs.BeeKEM.PPT.Frontier.InspectMirrorClosure
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

open Phase.Traffic

variable {d : Nat}

abbrev PageCode := (Nat × Nat) × Nat × Nat
def pageEncoding := encProd (encProd encUnary encUnary) (encProd encUnary encUnary)

def reversed (m q d j : Nat) := decide (j / Bands.width m q d = 1)

def page (m q d j l : Nat) : PageCode :=
  let n := Bands.size m q
  let v := j % Bands.width m q d
  let digit := (v / n^l) % n
  let block := (q+2)*(q+2)
  let a := digit / block
  let b := digit % block
  ((a / 2, a % 2), b / (q+2), b % (q+2))

theorem reversed_value (j : Bands.Mirror.Index M Q d) :
    reversed M Q d j.val = Bands.Mirror.forward j := by
  rw [Bool.eq_iff_iff, reversed, Bands.Mirror.forward, decide_eq_true_eq, decide_eq_true_eq,
    Fin.ext_iff]
  rfl

theorem page_value (j : Bands.Mirror.Index M Q d) (l : Fin d) :
    let b := Bands.Mirror.readBook j l
    page M Q d j.val l.val = ((b.1.1.val,b.1.2.val),b.2.1.val,b.2.2.val) := by
  rfl

section Time
variable {m q j l n v : A → Nat}

@[fun_prop] theorem pageSize_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun a ↦ Bands.size (m a) (q a)) enc encUnary := by
  have w := unary_add' hq (.const 2)
  exact unary_mul' (unary_mul' (unary_add' hm (.const 1)) (.const 2)) (unary_mul' w w)

@[fun_prop] theorem pageWidth_time (d : Nat) (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun a ↦ Bands.width (m a) (q a) d) enc encUnary :=
  (unary_pow d).comp (pageSize_time hm hq)

@[fun_prop] theorem reversed_time (d : Nat) (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ reversed (m a) (q a) d (j a)) enc encBool :=
  (unary_div' hj (pageWidth_time d hm hq)).decide_eq' (.const 1)

theorem divPow_time (hv : ComputableInPolyTime v enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun a ↦ v a / (n a ^ l a)) enc encUnary := by
  have p := binary_pow' (unary_to_binary.comp hn) hl
  have upper := binary_min_unary' hv (binary_div' (unary_to_binary.comp hv) p)
  simpa only [Function.comp_apply, min_eq_right (Nat.div_le_self _ _)] using upper

@[fun_prop] theorem page_time (d : Nat) (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun a ↦ page (m a) (q a) d (j a) (l a)) enc pageEncoding := by
  have n := pageSize_time hm hq
  have v := unary_mod' hj (pageWidth_time d hm hq)
  have digit := unary_mod' (divPow_time v n hl) n
  have w := unary_add' hq (.const 2)
  have block := unary_mul' w w
  have a := unary_div' digit block
  have b := unary_mod' digit block
  exact ((unary_div' a (.const 2)).prod (unary_mod' a (.const 2))).prod
    ((unary_div' b w).prod (unary_mod' b w))

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

module

public import Proofs.BeeKEM.PPT.Frontier.EditBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Edits

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

variable {A : Type} {enc : A ↪ Word}

@[fun_prop] theorem radix_time {M Q : A → Nat}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary) :
    ComputableInPolyTime (fun a ↦ Neighborhood.radix (M a) (Q a)) enc encUnary :=
  unary_add' (unary_add' (unary_add' hm (.const 1)) (unary_add' hq (.const 1))) (.const 1)

@[fun_prop] theorem alphabet_time {M Q h : A → Nat}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun a ↦ alphabet (M a) (Q a) (h a)) enc encUnary :=
  unary_mul' (radix_time hm hq) (unary_add' hh (.const 1))

@[fun_prop] theorem width_time (d : Nat) {M Q h : A → Nat}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun a ↦ width (M a) (Q a) (h a) d) enc encUnary :=
  (unary_pow d).comp (alphabet_time hm hq hh)

@[fun_prop] theorem lookup_time (d : Nat) {M Q h c x : A → Nat}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ lookup (M a) (Q a) (h a) (c a) (x a) d) enc encUnary := by
  induction d generalizing c with
  | zero => exact .const 0
  | succ d ih =>
    have base := radix_time hm hq
    have same := (unary_mod' hc base).decide_eq' hx
    have value := unary_mod' (unary_div' hc base) (unary_add' hh (.const 1))
    exact same.ite_decide value (ih (unary_div' hc (alphabet_time hm hq hh)))

@[fun_prop] theorem init_time (d : Nat) {M Q h c x : A → Nat}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ init (M a) (Q a) (h a) d (c a) (x a)) enc encBool :=
  unary_lt' (.const 0) (lookup_time d hm hq hh hc hx)

@[fun_prop] theorem row_time (d : Nat) {M Q h c i j : A → Nat}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ row (M a) (Q a) (h a) d (c a) (i a) (j a)) enc encUnary :=
  (hj.decide_eq' hi).ite_decide hh
    (lookup_time d hm hq hh hc (unary_add' (unary_add' hm (.const 1)) hj))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Edits

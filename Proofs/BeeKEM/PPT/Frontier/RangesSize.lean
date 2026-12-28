module

public import Proofs.BeeKEM.PPT.Frontier.RangesBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Levels Levels.Online
open Levels.Online.Adaptive (Policy Listing)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

namespace Ranges

variable {M Q d : Nat}

variable {A : Type} {enc : A ↪ Word}

@[fun_prop] theorem radix_time {m q : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun a ↦ radix (m a) (q a)) enc encUnary := by
  have n := unary_add' hq (.const 2)
  exact unary_mul' (unary_add' hm (.const 1))
    (unary_mul' (.const 2) (unary_mul' n (unary_mul' n n)))

@[fun_prop] theorem width_time (d : Nat) {m q : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun a ↦ width (m a) (q a) d) enc encUnary :=
  (unary_pow d).comp (radix_time hm hq)

end Ranges

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

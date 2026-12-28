module

public import Proofs.BeeKEM.PPT.Frontier.RepeatPlan
public import Proofs.BeeKEM.PPT.Frontier.RepeatCheap

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}

variable {d : Nat → Nat}

namespace Records.Digits

abbrev Budget (m q d : Nat → Nat) := Sampler.budget (bitsFor m q) d

theorem budget_time (sz : Sizes S m q r) (time : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime (Budget m q d) encUnary encUnary :=
  unary_mul' (width_time sz.members sz.queries sz.height) (FairRows.tries_time time)

def inputs (p : Inputs S W m q r) (time : ComputableInPolyTime d encUnary encUnary) :
    Inputs S W m q (Extra.width r (Budget m q d)) :=
  ⟨{ p.size with privateBits := unary_add' p.size.privateBits (budget_time p.size time) },
    p.program,p.good,p.coin⟩

def boxes (b : Boxes p) (time : ComputableInPolyTime d encUnary encUnary) :
    Boxes (inputs p time) := ⟨b.encrypt,b.time,b.ok⟩

end Records.Digits

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

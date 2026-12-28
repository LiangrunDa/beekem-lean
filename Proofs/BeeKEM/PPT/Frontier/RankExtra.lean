module

public import Proofs.BeeKEM.PPT.Frontier.RankPrint

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)

namespace Ranking

variable {M Q h k n : Nat} {A : Type} {enc : A ↪ Word}

open Phase.Private Phase.Private.Window
variable {P : Nat → Suite} {bits m q r N d : Nat → Nat} {S : Setup P bits} {W : Wire P}

variable {p : Inputs S W m q r}

theorem budget_time (time : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime (budget d) encUnary encUnary :=
  unary_mul' (.const 4) time

theorem extra_time (sz : Sizes S m q r) (time : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime (extra m q d) encUnary encUnary :=
  unary_mul' (width_time sz.members sz.queries) (FairRows.tries_time (budget_time time))

def inputs (p : Inputs S W m q r) (time : ComputableInPolyTime d encUnary encUnary) :
    Inputs S W m q (Extra.width r (extra m q d)) :=
  ⟨{ p.size with privateBits := unary_add' p.size.privateBits (extra_time p.size time) },
    p.program,p.good,p.coin⟩

def boxes (b : Boxes p) (time : ComputableInPolyTime d encUnary encUnary) :
    Boxes (inputs p time) := ⟨b.encrypt,b.time,b.ok⟩

end Ranking

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

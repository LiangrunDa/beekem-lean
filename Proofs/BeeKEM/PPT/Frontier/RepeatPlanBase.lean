module

public import Proofs.BeeKEM.PPT.Frontier.RepeatCode

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Digits

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.AddressSampler (rank)

abbrev bitsFor (m q : Nat → Nat) (z : Nat) := width (m z) (q z) (Varying.height q z)

abbrev tape (m q r N : Nat → Nat) := Extra.width r (Sampler.bitsFor (bitsFor m q) N)

abbrev pick (m q r N : Nat → Nat) (z : Nat) (a : Fin (Phase.Private.count (tape m q r N) z))
    (j : Fin (N z)) :=
  finFunctionFinEquiv.symm (Sampler.ticket r (bitsFor m q) N z a.val).2 j

def samples (m q r N : Nat → Nat) : Criteria m q (tape m q r N) :=
  fun z k a i t ↦ ∃ j, probe (Varying.height q z) k i t (pick m q r N z a j) = true

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Digits

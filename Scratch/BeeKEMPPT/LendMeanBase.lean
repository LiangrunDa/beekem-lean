module

public import Scratch.BeeKEMPPT.LendAxis

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend

open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits : Nat → Nat}

def observation (S : Setup P bits) (m q : Nat → Nat) (z k : Nat)
    (F : Mask (m z) (q z)) (A : Family (P z) (bits z) (m z) (q z))
    (i : Wide.Slot (q z)) (b : Bool) (j : Training.Draws S m q z) : Transcript (User (m z)) :=
  Training.observed (Varying.positive q z) (S.K z) (S.e z) (Notice.transform S m q z) k
    (A (funds F (Varying.positive q z) (S.fill z) (Census.sample S m q z j))) (S.pad z) i b
    (Training.side S m q z j)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend

module

public import Proofs.BeeKEM.PPT.Frontier.CopyRoot

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Live Live.Wide Live.Wide.Select

def put {M Q H N : Nat} {P : Suite} (s : Plain.Reserve P N M Q H)
    (a : Wide.Address M Q H) (b : Batch.Pair P) : Plain.Reserve P N M Q H :=
  ((((Function.update s.1.1.1.1 a b, s.1.1.1.2), s.1.1.2), s.1.2), s.2)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

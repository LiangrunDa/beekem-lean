module

public import Proofs.BeeKEM.PPT.Frontier.EndAccuracy

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces

open Cslib Turing.MultiTapeTM ComputableInPolyTime

def neg (F : EndClient.Code) : EndClient.Code := fun x ↦ !F x

theorem neg_fast {F : EndClient.Code} (h : EndClient.Fast F) : EndClient.Fast (neg F) :=
  bool_not.comp h

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces

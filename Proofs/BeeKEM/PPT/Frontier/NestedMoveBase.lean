module

public import Proofs.BeeKEM.PPT.Frontier.EndAccuracy
public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionFocus

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces

open Live Live.Wide Live.Wide.Select

variable {M : Nat}

def Good (Q k e d : Nat) (t : Transcript (User M)) : Prop :=
  Phase.Traffic.Bands.Mirror.Test e Q k t ∨ FairRows.Fits Q k d t

def Each (Q k e d : Nat) (t : Transcript (User M)) : Prop :=
  ∀ i : Wide.Slot Q, Good Q k e d (Levels.Survives.Focus.atSlot i t)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces

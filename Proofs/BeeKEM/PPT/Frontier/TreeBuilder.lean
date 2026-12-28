module

public import Proofs.BeeKEM.PPT.Frontier.TreeBuild
public import Proofs.BeeKEM.PPT.Frontier.Materialize

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

def treeBuilder : Builder where
  run := treeBuild
  time hc hi hm hd hs := treeBuild_time hc hi hm hd hs
  value W z := treeBuild_value W z

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

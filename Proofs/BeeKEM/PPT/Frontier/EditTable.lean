module

public import Proofs.BeeKEM.PPT.Frontier.RecordUnion
public import Proofs.BeeKEM.PPT.Frontier.EditPrint

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

namespace Records

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Layers
variable {P : Nat → Suite} {bits m q r L : Nat → Nat}
    {S : Setup P bits} {W : Wire P} {G : Layers.Plans m q (Varying.height q) L r}

variable {C B : Criteria m q r}

namespace Edits

def prefixPass (m q r : Nat → Nat) : Criteria m q r :=
  fun z k _ i x ↦
    (Evidence.byLog (q z) (Varying.height q z) k x).Valid (Layers.through m q z i)

def prefixTable (p : Inputs S W m q r) : Catalogue (prefixPass m q r) :=
  (catalogue (through_printed p)).congr fun _ _ _ _ _ _ _ ↦
    ⟨fun ⟨_,ok⟩ ↦ ok,fun ok ↦ ⟨0,ok⟩⟩

def covers (m q r : Nat → Nat) (d : Nat) := either (prefixPass m q r) (criterion m q r d)

def table (p : Inputs S W m q r) (d : Nat) : Catalogue (covers m q r d) :=
  (prefixTable p).union (book p d)

end Edits

end Records

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

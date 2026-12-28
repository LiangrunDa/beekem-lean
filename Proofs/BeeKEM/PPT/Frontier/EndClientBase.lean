module

public import Proofs.BeeKEM.PPT.Frontier.FocusSecurity
public import Proofs.BeeKEM.Security.SelectLevelsEndFilterFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.EndClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}

abbrev Code := (Nat × Nat) × Word → Bool

def Fast (F : Code) : Prop :=
  ComputableInPolyTime F (encProd (encProd encUnary encUnary) encBits) encBool

def test (m q : Nat → Nat) (F : Code) (z k : Nat) : EndFilter.Test (User (m z)) :=
  fun t ↦ ⟨F ((z,k), reportCode (q z) t),1⟩

def raw (q : Nat → Nat) (F : Code) (A : Phase.Private.Original P bits m σ r) (k : Nat) :
    Phase.Private.Original P bits m (Family.FinalTests.Memory m σ) r :=
  fun z j ↦ ⟨EndFilter.machine (test m q F z (clipped q z k)) (A z j).value,
    (A z j).steps+2⟩

def flex (F : Code) (T : Phase.Private.Tagged P bits m q σ r) (k : Nat) :
    Phase.Private.Tagged P bits m q (Family.FinalTests.Memory m σ) r :=
  fun z j ↦ ⟨EndFilter.marked (test m q F z (clipped q z k)) (T z j).value,
    (T z j).steps+2⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.EndClient

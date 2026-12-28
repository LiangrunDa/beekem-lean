module

public import Proofs.BeeKEM.PPT.Frontier.LayerSheet
public import Proofs.BeeKEM.PPT.Frontier.LayerPut
public import Proofs.BeeKEM.PPT.Frontier.ScreenFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Levels.Meter
open AllowedTargets (combine)

variable {A : Type} {enc : A ↪ Word}
    {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits} {W : Wire P}

def Locates (q L : Nat → Nat)
    (site : ∀ z, Nat → Fin (width L q z) → Levels.Meter.Place (m z) (q z)) : Prop :=
  ∃ g : (Nat × Nat) × Nat → Nat × Nat,
    ComputableInPolyTime g (encProd (encProd encUnary encUnary) encNat)
      (encProd encUnary encUnary) ∧ ∀ z k (j : Fin (width L q z)),
        g ((z,k),j.val) = ((site z k j).2.val, (site z k j).1.keep (site z k j).2)

def RawShape (S : Setup P bits) (D : RawSheets P bits m q (Varying.height q) L) : Prop :=
  ∀ z k i b, (combine (D z k).cell i b).fill = S.fill z ∧
    (combine (D z k).cell i b).encode = S.e z

def FlexShape (S : Setup P bits) (D : FlexSheets P bits m q (Varying.height q) L) : Prop :=
  ∀ z k i b, (combine (D z k).cell i b).fill = S.fill z

def RawReads (p : Inputs S W m q r) (D : RawSheets P bits m q (Varying.height q) L)
    (f : Observer) : Prop :=
  ∀ z k (i : Fin (width L q z)) b ps t vs us,
    f (((z,k),i.val,b),rawViewCode W z ps (p.reserve.code z t) vs us) =
      (combine (D z k).cell i b).observe ps t vs us

def FlexReads (p : Inputs S W m q r) (D : FlexSheets P bits m q (Varying.height q) L)
    (f : Observer) : Prop :=
  ∀ z k (i : Fin (width L q z)) b ps t aux vs keys,
    f (((z,k),i.val,b),flexViewCode S W z ps (p.reserve.code z t) aux vs keys) =
      (combine (D z k).cell i b).observe ps t aux vs keys

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

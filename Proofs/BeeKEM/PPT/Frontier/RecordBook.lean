module

public import Proofs.BeeKEM.PPT.Frontier.RecordSecurity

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

structure Catalogue {m q r : Nat → Nat} (C : Criteria m q r) where
  size : Nat → Nat
  plan : Layers.Plans m q (Varying.height q) size r
  print : Printed plan
  correct : Matches plan C

def either (C B : Criteria m q r) : Criteria m q r :=
  fun z k a i x ↦ C z k a i x ∨ B z k a i x

def Catalogue.congr (F : Catalogue C)
    (eq : ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ a i x, C z k a i x ↔ B z k a i x) :
    Catalogue B :=
  ⟨F.size, F.plan, F.print, fun z k pos le a i x ↦
    (F.correct z k pos le a i x).trans (eq z k pos le a i x)⟩

def listed (G : Layers.Plans m q (Varying.height q) L r) : Criteria m q r :=
  fun z k a i ↦ available (Varying.height q z) k ((G z k).groups a i)

def catalogue (u : Printed G) : Catalogue (listed G) :=
  ⟨L,G,u,fun _ _ _ _ _ _ _ ↦ Iff.rfl⟩

end Records

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

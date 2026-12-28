module

public import Proofs.BeeKEM.Security.CommonCostRouteCensusPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census.Meter

open IdealSecret
open Route.Meter (rawSeries flexSeries)

section Cells

variable {P : Suite} {X : Type} {m q h n : Nat} {F G : X → Component m q}
    {pick : RawPick P m q h X} {tag : FlexPick P m q h X}

theorem raw_eq (same : ∀ j ps x, F (pick j ps x) = G (pick j ps x))
    (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m) (pad : Bits n) :
    Route.rawCells F pick hh e fill k A pad = Route.rawCells G pick hh e fill k A pad := by
  funext j b
  unfold Route.rawCells
  congr 1
  funext ps w vs out
  rw [same]

theorem flex_eq (same : ∀ j ps x a, F (tag j ps x a) = G (tag j ps x a))
    (hh : 0 < h) (enc : P.DK → Bits n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) :
    Route.flexCells F tag hh enc fill k A pad = Route.flexCells G tag hh enc fill k A pad := by
  funext j b
  unfold Route.flexCells
  congr 1
  funext ps w a vs out
  rw [same]

end Cells

variable {P : Nat → Suite} {X : Nat → Type} {bits m q h L M : Nat → Nat}
    (J K : Route.Meter.Designs X m q L M)
    (pick : Route.Meter.Originals P X m q h L) (tag : Route.Meter.Tagged P X m q h L)

def RawAgree : Prop :=
  ∀ z k r j ps x, J z k (pick z k r j ps x) = K z k (pick z k r j ps x)

def FlexAgree : Prop :=
  ∀ z k r j ps x a, J z k (tag z k r j ps x a) = K z k (tag z k r j ps x a)

variable {J K pick tag} (rule : Residual.Rules m) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (A : Actors P bits m) (B : Derived.Actors P bits m q)

theorem RawAgree.score (same : RawAgree J K pick) :
    rawSeries J pick hh e fill pad A = rawSeries K pick hh e fill pad A := by
  funext z k
  apply congrArg AllowedTargets.combine
  funext r
  apply raw_eq
  intro j ps x
  rw [same z k r j ps x]

theorem FlexAgree.score (same : FlexAgree J K tag) :
    flexSeries J tag hh enc fill pad B = flexSeries K tag hh enc fill pad B := by
  funext z k
  apply congrArg AllowedTargets.combine
  funext r
  apply flex_eq
  intro j ps x a
  rw [same z k r j ps x a]

theorem RawAgree.probe (same : RawAgree J K pick) :
    rawPlans J rule pick hh e fill pad A = rawPlans K rule pick hh e fill pad A := by
  funext z k
  apply congrArg AllowedTargets.combine
  funext r
  apply raw_eq
  intro j ps x
  simp only [observe,same z k r j ps x]

theorem FlexAgree.probe (same : FlexAgree J K tag) :
    flexPlans J rule tag hh enc fill pad B = flexPlans K rule tag hh enc fill pad B := by
  funext z k
  apply congrArg AllowedTargets.combine
  funext r
  apply flex_eq
  intro j ps x a
  simp only [observe,same z k r j ps x a]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census.Meter

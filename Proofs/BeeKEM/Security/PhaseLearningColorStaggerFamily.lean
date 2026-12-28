module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

open Wide
open Wide.Select.Meter (Actor)
open Wide.Select.Lottery (RawPolicy FlexPolicy)
open Cost (Tick)

variable {P : Nat → Suite} {bits m q u : Nat → Nat}

abbrev Raw (P : Nat → Suite) (bits m : Nat → Nat) := ∀ z, Dispatch (P z) (bits z) (m z)
abbrev Flex (P : Nat → Suite) (bits m q : Nat → Nat) :=
  ∀ z, (Wide.Slot (q z) → (P z).PK) → Tick (Dispatch (P z) (bits z) (m z))

abbrev States (P : Nat → Suite) (bits m : Nat → Nat) := fun z ↦ Memory (P z) (bits z) (m z)

def original (A : Raw P bits m) : Actor.Original P bits m (States P bits m) :=
  fun z ↦ (A z).machine

def tagged (B : Flex P bits m q) : Actor.DerivedCode P bits m q (States P bits m) :=
  fun z t ↦ ⟨(B z t).value.machine,(B z t).steps+3⟩

def rawPlayer (A : Raw P bits m) : Actors P bits m := fun z ↦ (A z).player

def flexPlayer (B : Flex P bits m q) : Derived.Actors P bits m q := fun z t ↦ (B z t).value.player

def RawFits (A : Raw P bits m) (q u : Nat → Nat) : Prop :=
  ∀ z, (A z).Fits (q z+1) (u z)

def FlexFits (B : Flex P bits m q) (u : Nat → Nat) : Prop :=
  ∀ z tag, (B z tag).steps ≤ u z ∧ (B z tag).value.Fits (q z+1) (u z)

variable {A : Raw P bits m} {B : Flex P bits m q}

theorem RawFits.value (ok : RawFits A q u) :
    Actor.originals q (original A) = rawPlayer A :=
  funext fun z ↦ (ok z).player

theorem FlexFits.value (ok : FlexFits B u) :
    Actor.tagged (tagged B) = flexPlayer B :=
  funext fun z ↦ funext fun t ↦ (ok z t).2.player

theorem RawFits.permitted (ok : RawFits A q u) (pq : PolyBound q) (pu : PolyBound u)
    {Y : RawPolicy P bits m (States P bits m)} (actor : Y.player (original A)) :
    RawPolicy.Allowed Y q (original A) :=
  ⟨actor,_,Dispatch.cost_poly (pq.add (PolyBound.const 1)) pu,fun z ↦ (ok z).within⟩

theorem FlexFits.permitted (ok : FlexFits B u) (pq : PolyBound q) (pu : PolyBound u)
    {Y : FlexPolicy P bits m q (States P bits m)} (actor : Y.player (tagged B)) :
    FlexPolicy.Allowed Y (tagged B) := by
  refine ⟨actor,_,Dispatch.cost_poly (pq.add (PolyBound.const 1)) pu,?_⟩
  intro z t
  obtain ⟨cheap,bounded⟩ := ok z t
  refine ⟨?_,bounded.within⟩
  change (B z t).steps+3 ≤ Dispatch.cost (q z+1) (u z)
  unfold Dispatch.cost
  omega

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

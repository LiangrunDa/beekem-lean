module

public import Proofs.BeeKEM.Security.PhaseCostGuardRead
public import Proofs.BeeKEM.Security.LotteryCostPolicy
public import Proofs.BeeKEM.Security.PhaseByKeyBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Guard

open Cost (Tick)
open Wide.Select.Meter (Actor)

open IdealSecret Wide Wide.Select
open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Lottery (RawPolicy FlexPolicy)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B p : Nat → Nat}

def clean (A : Actors P bits m) : Actors P bits m :=
  fun z ↦ (shape (User (m z)) (P z) (bits z)).filter (A z)

def tagged (A : Derived.Actors P bits m q) : Derived.Actors P bits m q :=
  fun z t ↦ (shape (User (m z)) (P z) (bits z)).filter (A z t)

def guardRaw (A : Actor.Original P bits m σ) :
    Actor.Original P bits m (fun z ↦ Option (σ z)) :=
  fun z ↦ (shape (User (m z)) (P z) (bits z)).actor (A z)

def guardFlex (A : DerivedCode P bits m q σ) :
    DerivedCode P bits m q (fun z ↦ Option (σ z)) :=
  fun z t ↦
    let a := A z t
    ⟨(shape (User (m z)) (P z) (bits z)).actor a.value,a.steps+2⟩

theorem original_eq (q : Nat → Nat) (A : Actor.Original P bits m σ) :
    originals q (guardRaw A) = clean (originals q A) :=
  funext fun _ ↦ Rule.actor_eq ..

theorem tagged_eq (A : DerivedCode P bits m q σ) :
    Actor.tagged (guardFlex A) = tagged (Actor.tagged A) :=
  funext fun _ ↦ funext fun _ ↦ Rule.actor_eq ..

def RawCost (q p : Nat → Nat) (A : Actor.Original P bits m σ) : Prop :=
  ∀ z, (shape (User (m z)) (P z) (bits z)).Within (A z) (q z+1) (p z)

def FlexCost (p : Nat → Nat) (A : DerivedCode P bits m q σ) : Prop :=
  ∀ z t, (A z t).steps ≤ p z ∧
    (shape (User (m z)) (P z) (bits z)).Within (A z t).value (q z+1) (p z)

def cost (p : Nat → Nat) (z : Nat) := Rule.cost (p z) 8

theorem cost_poly (ok : PolyBound p) : PolyBound (cost p) :=
  Rule.cost_poly ok (PolyBound.const 8)

theorem raw_price {A : Actor.Original P bits m σ} (ok : RawCost q p A) :
    RawPrice q (cost p) (guardRaw A) :=
  fun z ↦ Rule.bounded _ _ (ok z) (shape_price ..)

theorem flex_price {A : DerivedCode P bits m q σ} (ok : FlexCost p A) :
    FlexPrice (cost p) (guardFlex A) := by
  intro z t
  obtain ⟨time,fee⟩ := ok z t
  refine ⟨?_,Rule.bounded _ _ fee (shape_price ..)⟩
  change (A z t).steps + 2 ≤ Rule.cost (p z) 8
  unfold Rule.cost
  omega

def rawPolicy (Y : RawPolicy P bits m σ) :
    RawPolicy P bits m (fun z ↦ Option (σ z)) where
  unit := Y.unit
  poly := Y.poly
  base := Y.base
  player B := ∃ A, Y.player A ∧ B = guardRaw A

def flexPolicy (Y : FlexPolicy P bits m q σ) :
    FlexPolicy P bits m q (fun z ↦ Option (σ z)) where
  unit := Y.unit
  poly := Y.poly
  base := Y.base
  player B := ∃ A, Y.player A ∧ B = guardFlex A

def RawAllowed (Y : RawPolicy P bits m σ) (q : Nat → Nat) (A : Actor.Original P bits m σ) :=
  Y.player A ∧ ∃ p, PolyBound p ∧ RawCost q p A

def FlexAllowed (Y : FlexPolicy P bits m q σ) (A : DerivedCode P bits m q σ) :=
  Y.player A ∧ ∃ p, PolyBound p ∧ FlexCost p A

theorem raw_allowed {Y : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (ok : RawAllowed Y q A) : RawPolicy.Allowed (rawPolicy Y) q (guardRaw A) := by
  obtain ⟨auth,p,pp,charge⟩ := ok
  exact ⟨⟨A,auth,rfl⟩,cost p,cost_poly pp,raw_price charge⟩

theorem flex_allowed {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (ok : FlexAllowed Y A) : FlexPolicy.Allowed (flexPolicy Y) (guardFlex A) := by
  obtain ⟨auth,p,pp,charge⟩ := ok
  exact ⟨⟨A,auth,rfl⟩,cost p,cost_poly pp,flex_price charge⟩

variable {J : Cuts q N} {U : ByKey.Tagged P bits m q h N B} {A : Derived.Actors P bits m q}

theorem budget (ok : Auto.Budget J A p) : Auto.Budget J (tagged A) p :=
  fun z i t ↦ window (ok z i t)

theorem key_reads (ok : ByKey.Reads J U A) : ByKey.Reads J U (tagged A) :=
  fun z k hk d t ↦ stage_reads (ok z k hk d t)

end Proofs.BeeKEM.Security.Live.Phase.Guard

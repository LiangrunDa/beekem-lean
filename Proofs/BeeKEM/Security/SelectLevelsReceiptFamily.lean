module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptLift

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Automatic

open Forecast (expanded longer upper)
open Cost (Tick)

abbrev Masks (m : Nat → Nat) := ∀ z, Instant.Rule (User (m z))

abbrev WithTags (P : Nat → Suite) (bits m q : Nat → Nat) (σ : Nat → Type) :=
  DrawCode (fun _ ↦ 0) (fun z ↦ Receipt.Tagged (P z) (m z) (bits z) (q z) (σ z))

abbrev WithoutTags (P : Nat → Suite) (bits m : Nat → Nat) (σ : Nat → Type) :=
  DrawCode (fun _ ↦ 0) (fun z ↦ Receipt.Code (P z) (m z) (bits z) (σ z))

abbrev Local (P : Nat → Suite) (m : Nat → Nat) (σ : Nat → Type) :=
  fun z ↦ Receipt.State (User (m z)) (P z) (σ z)

abbrev Memory (P : Nat → Suite) (bits m : Nat → Nat) (σ : Nat → Type) :=
  fun z ↦ Receipt.Memory (m z) (P z) (bits z) (σ z)

def FlexCost (T : WithTags P bits m q σ) :=
  Phase.Private.Fast T ∧ ∃ u, PolyBound u ∧ ∀ z j, Receipt.Fits (T z j).value (u z)

def RawCost (q : Nat → Nat) (A : WithoutTags P bits m σ) :=
  Phase.Private.Fast A ∧ ∃ u, PolyBound u ∧ ∀ z j, (A z j).value.Within (q z+1) (u z)

def receiveTags (T : Tagged P bits m q σ (fun _ ↦ 0)) :
    WithTags P bits m q (Local P m σ) := fun z j ↦
  ⟨Receipt.convertedTags (T z j).value,(T z j).steps+4⟩

def receivePlain (q : Nat → Nat) (A : Phase.Private.Original P bits m σ (fun _ ↦ 0)) :
    WithoutTags P bits m (Local P m σ) := fun z j ↦
  ⟨Receipt.receiver (A z j).value (q z+1),(A z j).steps+4⟩

variable {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}
    {B : WithTags P bits m q σ} {C : WithoutTags P bits m σ}
    (p : Masks m) (pm : PolyBound m) (pq : PolyBound q)

def tagged (B : WithTags P bits m q σ) :
    Tagged P bits m (expanded m q) (Memory P bits m σ) (fun _ ↦ 0) := fun z j ↦
  ⟨Receipt.tagged (p z) (B z j).value,(B z j).steps+4⟩

def original (q : Nat → Nat) (C : WithoutTags P bits m σ) :
    Phase.Private.Original P bits m (Memory P bits m σ) (fun _ ↦ 0) := fun z j ↦
  ⟨Receipt.outer (p z) (q z) (C z j).value,(C z j).steps+4⟩

theorem flex_strict (z : Nat) (ids : Slot (expanded m q z) → (P z).PK) :
    Instant.Strict (p z) (flexPlayer (tagged p B) 0 z ids) := by
  change Slot (Reserve.big (m z) (q z)) → (P z).PK at ids
  change Instant.Strict (p z) (Actor.select (Receipt.tagged (p z) (fix B 0 z)) ids)
  rw [Receipt.tagged_code]
  exact Receipt.strict _ _

theorem raw_strict (z : Nat) :
    Instant.Strict (p z) (rawPlayer (expanded m q) (original p q C) 0 z) := by
  change Instant.Strict (p z) ((Receipt.outer (p z) (q z) (fix C 0 z)).player (Reserve.big (m z) (q z)+1))
  rw [Receipt.outer_code]
  exact Receipt.strict _ _

include pq

theorem flex_cost (fast : FlexFast T) : FlexCost (receiveTags T) := by
  obtain ⟨⟨_,ps,s⟩,_,pu,ok⟩ := fast
  exact ⟨⟨_,ps.add (PolyBound.const 4),fun z j ↦ Nat.add_le_add_right (s z j) 4⟩,
    _,Instant.price_poly (pq.add (PolyBound.const 1)) pu,fun z j ↦ Receipt.converted_fits (ok z j)⟩

theorem raw_cost (fast : RawFast q A) : RawCost q (receivePlain q A) := by
  obtain ⟨⟨_,ps,s⟩,_,pu,ok⟩ := fast
  exact ⟨⟨_,ps.add (PolyBound.const 4),fun z j ↦ Nat.add_le_add_right (s z j) 4⟩,
    _,Instant.price_poly (pq.add (PolyBound.const 1)) pu,fun z j ↦ Receipt.within (ok z j)⟩

omit pq
include pm

theorem flex_fast (fast : FlexCost B) : FlexFast (tagged p B) := by
  obtain ⟨⟨_,ps,s⟩,_,pu,ok⟩ := fast
  exact ⟨⟨_,ps.add (PolyBound.const 4),fun z j ↦ Nat.add_le_add_right (s z j) 4⟩,
    _,Receipt.cost_poly pm pu,fun z j ↦ Receipt.fits _ (ok z j)⟩

theorem raw_fast (fast : RawCost q C) : RawFast (expanded m q) (original p q C) := by
  obtain ⟨⟨_,ps,s⟩,_,pu,ok⟩ := fast
  exact ⟨⟨_,ps.add (PolyBound.const 4),fun z j ↦ Nat.add_le_add_right (s z j) 4⟩,
    _,Receipt.cost_poly pm pu,fun z j ↦ Receipt.outer_cost _ _ _ (ok z j)⟩

end Automatic

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

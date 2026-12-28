module

public import Proofs.BeeKEM.Security.SelectLevelsVetoCost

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

namespace Screening

abbrev Tests (P : Nat → Suite) (bits m : Nat → Nat) (σ : Nat → Type) :=
  ∀ z, Veto.Check (User (m z)) (Response (User (m z)) (P z) (bits z)) (σ z)

variable {r : Nat → Nat}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (p : Tests P bits m σ) (keep : Bool)

abbrev Memory (σ : Nat → Type) := fun z ↦ Bool × σ z

def tagged (T : Tagged P bits m q σ r) : Tagged P bits m q (Memory σ) r :=
  fun z j ↦ ⟨Veto.tagged (p z) keep (T z j).value,(T z j).steps+3⟩

def original (A : Phase.Private.Original P bits m σ r) :
    Phase.Private.Original P bits m (Memory σ) r :=
  fun z j ↦ ⟨Veto.machine (A z j).value (p z) keep,(A z j).steps+3⟩

def FlexPaid (T : Tagged P bits m q σ r) : Prop :=
  ∃ v, PolyBound v ∧ ∀ z j ids, Veto.Paid (((T z j).value ids).value) (p z) (q z+1) (v z)

def RawPaid (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) : Prop :=
  ∃ v, PolyBound v ∧ ∀ z j, Veto.Paid (A z j).value (p z) (q z+1) (v z)

theorem flex_fast (ok : FlexFast T) (paid : FlexPaid p T) : FlexFast (tagged p keep T) := by
  obtain ⟨⟨u,pu,start⟩,a,pa,old⟩ := ok
  obtain ⟨v,pv,bound⟩ := paid
  exact ⟨⟨_,pu.add (PolyBound.const 3),fun z j ↦ Nat.add_le_add_right (start z j) 3⟩,
    _,Veto.price_poly pa pv,fun z j ↦ Veto.fits (old z j) (bound z j)⟩

theorem raw_fast (ok : RawFast q A) (paid : RawPaid p q A) : RawFast q (original p keep A) := by
  obtain ⟨⟨u,pu,start⟩,a,pa,old⟩ := ok
  obtain ⟨v,pv,bound⟩ := paid
  exact ⟨⟨_,pu.add (PolyBound.const 3),fun z j ↦ Nat.add_le_add_right (start z j) 3⟩,
    _,Veto.price_poly pa pv,fun z j ↦ Veto.within (old z j) (bound z j)⟩

theorem flex_player (i z : Nat) (ids : Slot (q z) → (P z).PK) :
    flexPlayer (tagged p keep T) i z ids =
      (Veto.machine ((fix T i z) ids).value (p z) keep).player (q z+1) := rfl

theorem raw_player (i z : Nat) :
    rawPlayer q (original p keep A) i z =
      (Veto.machine (fix A i z) (p z) keep).player (q z+1) := rfl

end Screening

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

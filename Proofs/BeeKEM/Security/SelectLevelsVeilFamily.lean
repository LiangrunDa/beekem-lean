module

public import Proofs.BeeKEM.Security.SelectLevelsVeilRate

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

structure Policy (m : Nat → Nat) where
  plan : ∀ z, Veil.Plan (User (m z))
  cheap : ∃ v, PolyBound v ∧ ∀ z, Veil.Paid (plan z) (v z)

def quiet (m : Nat → Nat) : Policy m :=
  ⟨fun _ ↦ Veil.quiet _,_,PolyBound.const 1,fun _ ↦ Veil.quiet_paid _⟩

variable {r : Nat → Nat} {d : Target.Selectors m q} {w : Nat → Nat}

abbrev Memory (P : Nat → Suite) (m : Nat → Nat) (σ : Nat → Type) :=
  fun z ↦ Veil.State (User (m z)) (P z) (Observe.State (User (m z)) × σ z)

def tagged (u : Policy m) (w : Nat → Nat) (T : Phase.Private.Tagged P bits m q σ r) :
    Phase.Private.Tagged P bits m q (Memory P m σ) r :=
  fun z j ↦ ⟨Veil.tagged (u.plan z) (w z) (T z j).value,(T z j).steps+2⟩

def original (u : Policy m) (w : Nat → Nat) (A : Phase.Private.Original P bits m σ r) :
    Phase.Private.Original P bits m (Memory P m σ) r :=
  fun z j ↦ ⟨Veil.protectedCode (u.plan z) (w z) (A z j).value,(A z j).steps+2⟩

variable {T : Phase.Private.Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

theorem flex_player (u : Policy m) (w : Nat → Nat) (j z : Nat) :
    flexPlayer (tagged u w T) j z =
      fun ids ↦ Veil.guard (u.plan z) (w z) (flexPlayer T j z ids) :=
  funext fun ids ↦ Veil.select (u.plan z) (w z) (fix T j z) ids

theorem raw_player (u : Policy m) (w : Nat → Nat) (j z : Nat) :
    rawPlayer q (original u w A) j z =
      Veil.guard (u.plan z) (w z) (rawPlayer q A j z) :=
  Veil.code (u.plan z) (w z) (fix A j z) (q z+1)

theorem flex_before (ok : Target.FlexBefore d T) (u : Policy m) (w : Nat → Nat) :
    Target.FlexBefore d (tagged u w T) := by
  intro z j ids
  rw [flex_player]
  exact Veil.before (ok z j ids) _ _

theorem raw_before (ok : Target.RawBefore d A) (u : Policy m) (w : Nat → Nat) :
    Target.RawBefore d (original u w A) := by
  intro z j
  rw [raw_player]
  exact Veil.before (ok z j) _ _

theorem flex_fast (pq : PolyBound q) (ok : FlexFast T) (u : Policy m)
    (w : Nat → Nat) : FlexFast (tagged u w T) := by
  obtain ⟨⟨p,pp,start⟩,a,pa,old⟩ := ok
  obtain ⟨b,pb,cost⟩ := u.cheap
  exact ⟨⟨_,pp.add (PolyBound.const 2),fun z j ↦ Nat.add_le_add_right (start z j) 2⟩,
    _,Veil.fee_poly (pq.add (PolyBound.const 1)) pa pb,fun z j ↦
      Veil.fits (old z j) (cost z) (w z)⟩

theorem raw_fast (pq : PolyBound q) (ok : RawFast q A) (u : Policy m)
    (w : Nat → Nat) : RawFast q (original u w A) := by
  obtain ⟨⟨p,pp,start⟩,a,pa,old⟩ := ok
  obtain ⟨b,pb,cost⟩ := u.cheap
  exact ⟨⟨_,pp.add (PolyBound.const 2),fun z j ↦ Nat.add_le_add_right (start z j) 2⟩,
    _,Veil.fee_poly (pq.add (PolyBound.const 1)) pa pb,fun z j ↦
      Veil.bound (old z j) (cost z) (w z)⟩

variable (pq : PolyBound q) (u : Policy m) (w : Nat → Nat)

def flex (T : FlexCase P bits m q) : FlexCase P bits m q :=
  ⟨_,T.d,tagged u w T.player,flex_fast pq T.fast u w,flex_before T.before u w⟩

def raw (A : RawCase P bits m q) : RawCase P bits m q :=
  ⟨_,A.d,original u w A.player,raw_fast pq A.fast u w,raw_before A.before u w⟩

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

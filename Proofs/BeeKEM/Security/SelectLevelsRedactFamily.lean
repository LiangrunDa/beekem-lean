module

public import Proofs.BeeKEM.Security.SelectLevelsRedactRate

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

namespace PublicKeys

variable {r : Nat → Nat} {d : Target.Selectors m q}

abbrev Memory (P : Nat → Suite) (bits m : Nat → Nat) (σ : Nat → Type) :=
  fun z ↦ Redact.Memory (User (m z)) (P z) (bits z) (σ z)

def tagged (fill : ∀ z, (P z).SK) (w : Schedule q) (T : Phase.Private.Tagged P bits m q σ r) :
    Phase.Private.Tagged P bits m q (Memory P bits m σ) r :=
  fun z j ↦ ⟨Redact.tagged (fill z) (w.win z) (T z j).value,(T z j).steps+2⟩

def original (fill : ∀ z, (P z).SK) (w : Schedule q) (A : Phase.Private.Original P bits m σ r) :
    Phase.Private.Original P bits m (Memory P bits m σ) r :=
  fun z j ↦ ⟨Redact.machine (fill z) (w.win z) (A z j).value,(A z j).steps+2⟩

variable {T : Phase.Private.Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

theorem flex_player (fill : ∀ z, (P z).SK) (w : Schedule q) (j z : Nat) :
    flexPlayer (tagged fill w T) j z =
      fun ids ↦ Redact.overlay (fill z) (w.win z) (flexPlayer T j z ids) :=
  funext fun ids ↦ Redact.select (fill z) (w.win z) (fix T j z) ids

theorem raw_player (fill : ∀ z, (P z).SK) (w : Schedule q) (j z : Nat) :
    rawPlayer q (original fill w A) j z =
      Redact.overlay (fill z) (w.win z) (rawPlayer q A j z) :=
  Redact.code (fill z) (w.win z) (fix A j z) (q z+1)

theorem flex_before (ok : Target.FlexBefore d T) (fill : ∀ z, (P z).SK) (w : Schedule q) :
    Target.FlexBefore d (tagged fill w T) := by
  intro z j ids
  rw [flex_player]
  exact Redact.before _ _ (ok z j ids)

theorem raw_before (ok : Target.RawBefore d A) (fill : ∀ z, (P z).SK) (w : Schedule q) :
    Target.RawBefore d (original fill w A) := by
  intro z j
  rw [raw_player]
  exact Redact.before _ _ (ok z j)

theorem flex_fast (pq : PolyBound q) (ok : FlexFast T) (fill : ∀ z, (P z).SK)
    (w : Schedule q) : FlexFast (tagged fill w T) := by
  obtain ⟨⟨p,pp,start⟩,a,pa,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 2),fun z j ↦ Nat.add_le_add_right (start z j) 2⟩,
    _,Redact.price_poly (pq.add (PolyBound.const 2)) pa,fun z j ↦
      Redact.fits (old z j) (w.cap z)⟩

theorem raw_fast (pq : PolyBound q) (ok : RawFast q A) (fill : ∀ z, (P z).SK)
    (w : Schedule q) : RawFast q (original fill w A) := by
  obtain ⟨⟨p,pp,start⟩,a,pa,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 2),fun z j ↦ Nat.add_le_add_right (start z j) 2⟩,
    _,Redact.price_poly (pq.add (PolyBound.const 2)) pa,fun z j ↦
      Redact.within (old z j) (w.cap z)⟩

end PublicKeys

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

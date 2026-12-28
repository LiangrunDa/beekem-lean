module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedFlat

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

namespace Extra

variable {r : Nat → Nat} {d : Target.Selectors m q}

abbrev Memory (P : Nat → Suite) (σ : Nat → Type) :=
  fun z ↦ Uncached.Memory (P z) (σ z)

def tagged (fill : ∀ z, (P z).SK) (c : Distinct.Rank q) (w : Schedule q) (a : Nat → Nat) (T : Phase.Private.Tagged P bits m q σ r) :
    Phase.Private.Tagged P bits m q (Memory P σ) r :=
  fun z j ↦ ⟨Uncached.tagged (fill z) ((c z).val+1) (w.win z) (a z) (T z j).value,(T z j).steps+2⟩

def original (fill : ∀ z, (P z).SK) (c : Distinct.Rank q) (w : Schedule q) (a : Nat → Nat) (A : Phase.Private.Original P bits m σ r) :
    Phase.Private.Original P bits m (Memory P σ) r :=
  fun z j ↦ ⟨Uncached.machine (fill z) ((c z).val+1) (w.win z) (a z) (A z j).value,(A z j).steps+2⟩

variable {T : Phase.Private.Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

theorem flex_player (fill : ∀ z, (P z).SK) (c : Distinct.Rank q) (w : Schedule q) (a : Nat → Nat) (j z : Nat) :
    flexPlayer (tagged fill c w a T) j z =
      fun ids ↦ Uncached.player (fill z) ((c z).val+1) (w.win z) (a z) (flexPlayer T j z ids) :=
  funext fun ids ↦ Uncached.select (fill z) ((c z).val+1) (w.win z) (a z) (fix T j z) ids

theorem raw_player (fill : ∀ z, (P z).SK) (c : Distinct.Rank q) (w : Schedule q) (a : Nat → Nat) (j z : Nat) :
    rawPlayer q (original fill c w a A) j z =
      Uncached.player (fill z) ((c z).val+1) (w.win z) (a z) (rawPlayer q A j z) :=
  Uncached.code (fill z) ((c z).val+1) (w.win z) (a z) (fix A j z) (q z+1)

theorem flex_before (ok : Target.FlexBefore d T) (fill : ∀ z, (P z).SK) (c : Distinct.Rank q) (w : Schedule q) (a : Nat → Nat) :
    Target.FlexBefore d (tagged fill c w a T) := by
  intro z j ids
  rw [flex_player]
  exact Uncached.before _ _ _ _ (ok z j ids)

theorem raw_before (ok : Target.RawBefore d A) (fill : ∀ z, (P z).SK) (c : Distinct.Rank q) (w : Schedule q) (a : Nat → Nat) :
    Target.RawBefore d (original fill c w a A) := by
  intro z j
  rw [raw_player]
  exact Uncached.before _ _ _ _ (ok z j)

theorem flex_fast (pq : PolyBound q) (ok : FlexFast T) (fill : ∀ z, (P z).SK)
    (c : Distinct.Rank q) (w : Schedule q) (a : Nat → Nat) (cap : ∀ z, a z ≤ q z+1) :
    FlexFast (tagged fill c w a T) := by
  obtain ⟨⟨p,pp,start⟩,u,pa,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 2),fun z j ↦ Nat.add_le_add_right (start z j) 2⟩,
    _,Uncached.price_poly (pq.add (PolyBound.const 2)) pa,fun z j ↦
      Uncached.fits (old z j) (Nat.le_succ _) (Nat.lt_succ_of_lt (c z).isLt) (w.cap z) ((cap z).step)⟩

theorem raw_fast (pq : PolyBound q) (ok : RawFast q A) (fill : ∀ z, (P z).SK)
    (c : Distinct.Rank q) (w : Schedule q) (a : Nat → Nat) (cap : ∀ z, a z ≤ q z+1) :
    RawFast q (original fill c w a A) := by
  obtain ⟨⟨p,pp,start⟩,u,pa,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 2),fun z j ↦ Nat.add_le_add_right (start z j) 2⟩,
    _,Uncached.price_poly (pq.add (PolyBound.const 2)) pa,fun z j ↦
      Uncached.within (old z j) (Nat.le_succ _) (Nat.lt_succ_of_lt (c z).isLt) (w.cap z) ((cap z).step)⟩

end Extra

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

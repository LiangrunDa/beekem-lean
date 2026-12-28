module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysRate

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

namespace Timely

def plan (d : Target.Selectors m q) (w : Schedule q) (z : Nat) : LateKeys.Rule (User (m z)) :=
  LateKeys.allow (w.win z) (d z).2.2.1

variable {r : Nat → Nat} {d : Target.Selectors m q}

abbrev Memory (P : Nat → Suite) (m : Nat → Nat) (σ : Nat → Type) :=
  fun z ↦ LateKeys.State (User (m z)) (P z) (Observe.State (User (m z)) × σ z)

def tagged (a : Target.Selectors m q) (w : Schedule q) (T : Phase.Private.Tagged P bits m q σ r) :
    Phase.Private.Tagged P bits m q (Memory P m σ) r :=
  fun z j ↦ ⟨LateKeys.tagged (plan a w z) (w.win z) (T z j).value,(T z j).steps+2⟩

def original (a : Target.Selectors m q) (w : Schedule q) (A : Phase.Private.Original P bits m σ r) :
    Phase.Private.Original P bits m (Memory P m σ) r :=
  fun z j ↦ ⟨LateKeys.protectedCode (plan a w z) (w.win z) (A z j).value,(A z j).steps+2⟩

variable {T : Phase.Private.Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

theorem flex_player (a : Target.Selectors m q) (w : Schedule q) (j z : Nat) :
    flexPlayer (tagged a w T) j z =
      fun ids ↦ LateKeys.guard (plan a w z) (w.win z) (flexPlayer T j z ids) :=
  funext fun ids ↦ LateKeys.select (plan a w z) (w.win z) (fix T j z) ids

theorem raw_player (a : Target.Selectors m q) (w : Schedule q) (j z : Nat) :
    rawPlayer q (original a w A) j z =
      LateKeys.guard (plan a w z) (w.win z) (rawPlayer q A j z) :=
  LateKeys.code (plan a w z) (w.win z) (fix A j z) (q z+1)

theorem flex_before (ok : Target.FlexBefore d T) (a : Target.Selectors m q) (w : Schedule q) :
    Target.FlexBefore d (tagged a w T) := by
  intro z j ids
  rw [flex_player]
  exact LateKeys.before (ok z j ids) _ _

theorem raw_before (ok : Target.RawBefore d A) (a : Target.Selectors m q) (w : Schedule q) :
    Target.RawBefore d (original a w A) := by
  intro z j
  rw [raw_player]
  exact LateKeys.before (ok z j) _ _

theorem flex_fast (pq : PolyBound q) (ok : FlexFast T) (a : Target.Selectors m q)
    (w : Schedule q) : FlexFast (tagged a w T) := by
  obtain ⟨⟨p,pp,start⟩,u,pa,old⟩ := ok
  have pb := LateKeys.fee_poly (pq.add (PolyBound.const 1))
  exact ⟨⟨_,pp.add (PolyBound.const 2),fun z j ↦ Nat.add_le_add_right (start z j) 2⟩,
    _,LateKeys.fullFee_poly (pq.add (PolyBound.const 1)) pa pb,fun z j ↦
      LateKeys.fits (old z j) (LateKeys.allowed _ _ _) (w.win z)⟩

theorem raw_fast (pq : PolyBound q) (ok : RawFast q A) (a : Target.Selectors m q)
    (w : Schedule q) : RawFast q (original a w A) := by
  obtain ⟨⟨p,pp,start⟩,u,pa,old⟩ := ok
  have pb := LateKeys.fee_poly (pq.add (PolyBound.const 1))
  exact ⟨⟨_,pp.add (PolyBound.const 2),fun z j ↦ Nat.add_le_add_right (start z j) 2⟩,
    _,LateKeys.fullFee_poly (pq.add (PolyBound.const 1)) pa pb,fun z j ↦
      LateKeys.bound (old z j) (LateKeys.allowed _ _ _) (w.win z)⟩

end Timely

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

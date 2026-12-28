module

public import Proofs.BeeKEM.Security.SelectLevelsSummitSum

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

namespace Adaptive

open Distinct (Rank)
open Lottery.Retry (mean)

variable {r : Nat → Nat}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (c : Rank q)

abbrev Memory (m : Nat → Nat) (σ : Nat → Type) :=
  fun z ↦ Summit.Memory (User (m z)) (σ z)

def tagged (T : Tagged P bits m q σ r) : Tagged P bits m q (Memory m σ) r :=
  fun z j ↦ ⟨Summit.tagged ((c z).val+1) (T z j).value,(T z j).steps+6⟩

def original (A : Phase.Private.Original P bits m σ r) :
    Phase.Private.Original P bits m (Memory m σ) r :=
  fun z j ↦ ⟨Summit.machine ((c z).val+1) (A z j).value (q z+1),(A z j).steps+6⟩

theorem flex_player (i z : Nat) :
    flexPlayer (tagged c T) i z =
      fun ids ↦ Summit.part ((c z).val+1) (flexPlayer T i z ids) :=
  Summit.select _ (fix T i z)

theorem raw_player (i z : Nat) :
    rawPlayer q (original c A) i z =
      Summit.part ((c z).val+1) (rawPlayer q A i z) :=
  Summit.realizes _ (fix A i z) _

theorem flex_fast (pq : PolyBound q) (ok : FlexFast T) : FlexFast (tagged c T) := by
  obtain ⟨⟨u,pu,start⟩,a,pa,old⟩ := ok
  exact ⟨⟨_,pu.add (PolyBound.const 6),fun z j ↦ Nat.add_le_add_right (start z j) 6⟩,
    _,Summit.price_poly (pq.add (PolyBound.const 1)) pa,fun z j ↦ Summit.fits _ (old z j)⟩

theorem raw_fast (pq : PolyBound q) (ok : RawFast q A) : RawFast q (original c A) := by
  obtain ⟨⟨u,pu,start⟩,a,pa,old⟩ := ok
  exact ⟨⟨_,pu.add (PolyBound.const 6),fun z j ↦ Nat.add_le_add_right (start z j) 6⟩,
    _,Summit.price_poly (pq.add (PolyBound.const 1)) pa,fun z j ↦ Summit.within _ (old z j)⟩

end Adaptive

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

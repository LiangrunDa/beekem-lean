module

public import Proofs.BeeKEM.Security.SelectLevelsCollectFamily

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

namespace Stored

variable {r : Nat → Nat} {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (pq : PolyBound q) (fill : ∀ z, (P z).SK) (w : Schedule q) (c : Distinct.Rank q)

include pq in
theorem expand_fast (ok : FlexFast T) : FlexFast (expand fill w c T) := by
  obtain ⟨⟨p,pp,start⟩,a,pa,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 4),fun z j ↦ Nat.add_le_add_right (start z j) 4⟩,
    _,Collect.price_poly ((poly pq).add (PolyBound.const 2)) pa,fun z j ↦
      Collect.fits (old z j) _ (Nat.le_succ _) ((longerWindow w).cap z)⟩

include pq in
theorem extend_fast (ok : RawFast q A) : RawFast (doubled q) (extend fill w c A) := by
  obtain ⟨⟨p,pp,start⟩,a,pa,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 4),fun z j ↦ Nat.add_le_add_right (start z j) 4⟩,
    _,Collect.price_poly ((poly pq).add (PolyBound.const 2)) pa,fun z j ↦
      Collect.within_cost (old z j) (Nat.le_succ _) ((longerWindow w).cap z)⟩

def tagged (T : Tagged P bits m q σ r) :=
  Timely.tagged (Timely.targets m (index c)) (one (doubled q))
    (PublicKeys.tagged fill (one (doubled q))
      (PublicKeys.tagged fill (longerWindow w)
        (expand fill w c (FinalTests.tagged (Shorter.test m pq) w.win T))))

theorem flex_player (i z : Nat) :
    flexPlayer (tagged pq fill w c T) i z =
      fun ids ↦ Collect.outer (fill z) (w.win z) (index c z)
        (flexPlayer T i z (ids ∘ Collect.slot (longer q z))) := by
  rw [tagged,Timely.flex_player,PublicKeys.flex_player,PublicKeys.flex_player,
    flex_expand,FinalTests.flex_player]
  rfl

theorem flex_fast (ok : FlexFast T) : FlexFast (tagged pq fill w c T) :=
  Timely.flex_fast (poly pq) (PublicKeys.flex_fast (poly pq) (PublicKeys.flex_fast (poly pq)
    (expand_fast pq fill w c (FinalTests.flex_fast pq ok (Shorter.test m pq) w.pos))
    fill (longerWindow w)) fill (one (doubled q))) _ _

def original (A : Phase.Private.Original P bits m σ r) :=
  Timely.original (Timely.targets m (index c)) (one (doubled q))
    (PublicKeys.original fill (one (doubled q))
      (PublicKeys.original fill (longerWindow w)
        (extend fill w c (FinalTests.original (Shorter.test m pq) w.win A))))

theorem raw_player (i z : Nat) :
    rawPlayer (doubled q) (original pq fill w c A) i z =
      Collect.outer (fill z) (w.win z) (index c z)
        (rawPlayer q A i z) := by
  rw [original,Timely.raw_player,PublicKeys.raw_player,PublicKeys.raw_player,
    raw_extend,FinalTests.raw_player]
  rfl

theorem raw_fast (ok : RawFast q A) : RawFast (doubled q) (original pq fill w c A) :=
  Timely.raw_fast (poly pq) (PublicKeys.raw_fast (poly pq) (PublicKeys.raw_fast (poly pq)
    (extend_fast pq fill w c (FinalTests.raw_fast pq ok (Shorter.test m pq) w.pos))
    fill (longerWindow w)) fill (one (doubled q))) _ _

end Stored

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

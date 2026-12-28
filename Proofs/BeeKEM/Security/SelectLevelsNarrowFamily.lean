module

public import Proofs.BeeKEM.Security.SelectLevelsNarrowBefore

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

namespace Shorter

def cut (w : Schedule q) (b : Nat → Nat) (hb : ∀ z, 0 < b z) : Schedule q :=
  ⟨fun z ↦ min (b z) (w.win z),fun z ↦ le_min (hb z) (w.pos z),
    fun z ↦ (min_le_right _ _).trans (w.cap z)⟩

def test (m : Nat → Nat) (pq : PolyBound q) : Spot.Test m q where
  run _ k := Veil.test k
  cheap :=
    ⟨_,Cost.check_poly (pq.add (PolyBound.const 1)) (pq.add (PolyBound.const 1)),
      fun _ _ _ _ len views ↦ Cost.check_steps len views⟩

variable {r : Nat → Nat} {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (pq : PolyBound q) (fill : ∀ z, (P z).SK) (w : Schedule q) (c : Distinct.Rank q)
    (b : Nat → Nat) (hb : ∀ z, 0 < b z)

def tagged (T : Tagged P bits m q σ r) :=
  Timely.tagged (Timely.targets m c) (cut w b hb)
    (PublicKeys.tagged fill (cut w b hb)
      (PublicKeys.tagged fill w (FinalTests.tagged (test m pq) w.win T)))

theorem flex_player (i z : Nat) :
    flexPlayer (tagged pq fill w c b hb T) i z =
      fun ids ↦ Narrow.outer (fill z) (b z) (w.win z) (c z) (flexPlayer T i z ids) := by
  rw [tagged,Timely.flex_player,PublicKeys.flex_player,PublicKeys.flex_player,FinalTests.flex_player]
  rfl

theorem flex_fast (fast : FlexFast T) :
    FlexFast (tagged pq fill w c b hb T) :=
  Timely.flex_fast pq (PublicKeys.flex_fast pq (PublicKeys.flex_fast pq
    (FinalTests.flex_fast pq fast (test m pq) w.pos) fill w) fill (cut w b hb)) _ _

def original (A : Phase.Private.Original P bits m σ r) :=
  Timely.original (Timely.targets m c) (cut w b hb)
    (PublicKeys.original fill (cut w b hb)
      (PublicKeys.original fill w (FinalTests.original (test m pq) w.win A)))

theorem raw_player (i z : Nat) :
    rawPlayer q (original pq fill w c b hb A) i z =
      Narrow.outer (fill z) (b z) (w.win z) (c z) (rawPlayer q A i z) := by
  rw [original,Timely.raw_player,PublicKeys.raw_player,PublicKeys.raw_player,FinalTests.raw_player]
  rfl

theorem raw_fast (fast : RawFast q A) :
    RawFast q (original pq fill w c b hb A) :=
  Timely.raw_fast pq (PublicKeys.raw_fast pq (PublicKeys.raw_fast pq
    (FinalTests.raw_fast pq fast (test m pq) w.pos) fill w) fill (cut w b hb)) _ _

end Shorter

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

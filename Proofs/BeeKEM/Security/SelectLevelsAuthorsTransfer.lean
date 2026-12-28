module

public import Proofs.BeeKEM.Security.SelectLevelsAuthorsMass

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (sparse : Sparse S) {p r : PublicEvent m}
include pm pq room sparse

section
variable (T : FlexCase P bits m q)

theorem RealSub.flex_mass (sub : RealSub q p r) (few : UniformSmall (flexMass hh S T r)) :
    UniformSmall (flexMass hh S T p) := by
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine (few.add rare).mono fun z k pos ↦ ?_
  let j := clipped q z k
  have bound := Replay.mass_le_of_sub (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (S.S z) (p z j) (r z j)
    (Actor.tagged_limit (fix T.player 0) z) (space q z)
    (sub z j (clipped_pos q z pos) (clipped_le q z k))
  unfold flexMass
  rw [← flex_event_height (Varying.positive q) hh S (enough q) room p T z j,
    ← flex_event_height (Varying.positive q) hh S (enough q) room r T z j]
  exact bound

theorem RealSub.flex_small (sub : RealSub q p (exceptFor r)) (all : flexSupports hh S T r) :
    WindowSmall q (flexEvent hh S T p) :=
  flex_small_of_mass hh S T (sub.flex_mass pm pq room sparse T (flex_mass_zero hh S T all))

theorem RealIff.flex_close (same : RealIff q p r) :
    Residual.Close (fun z k ↦ flexEvent hh S T p z (clipped q z k))
      (fun z k ↦ flexEvent hh S T r z (clipped q z k)) := by
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine (rare.add rare).mono fun z k pos ↦ ?_
  let j := clipped q z k
  have bound := Replay.signed_of_eq (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (S.S z) (r z j) (p z j)
    (Actor.tagged_limit (fix T.player 0) z) (space q z)
    (fun t run ↦ (same z j (clipped_pos q z pos) (clipped_le q z k) t run).symm)
  simp only [magnitude,flexEvent]
  rw [← flex_event_height (Varying.positive q) hh S (enough q) room p T z j,
    ← flex_event_height (Varying.positive q) hh S (enough q) room r T z j]
  exact bound

end

section
variable (A : RawCase P bits m q)

theorem RealSub.raw_mass (sub : RealSub q p r) (few : UniformSmall (rawMass hh S A r)) :
    UniformSmall (rawMass hh S A p) := by
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine (few.add rare).mono fun z k pos ↦ ?_
  let j := clipped q z k
  have bound := Replay.mass_le_of_sub (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (p z j) (r z j)
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z)
    (sub z j (clipped_pos q z pos) (clipped_le q z k))
  unfold rawMass
  rw [← raw_event_height (Varying.positive q) hh S (enough q) room p A z j,
    ← raw_event_height (Varying.positive q) hh S (enough q) room r A z j]
  exact bound

theorem RealSub.raw_small (sub : RealSub q p (exceptFor r)) (all : rawSupports hh S A r) :
    WindowSmall q (rawEvent hh S A p) :=
  raw_small_of_mass hh S A (sub.raw_mass pm pq room sparse A (raw_mass_zero hh S A all))

theorem RealIff.raw_close (same : RealIff q p r) :
    Residual.Close (fun z k ↦ rawEvent hh S A p z (clipped q z k))
      (fun z k ↦ rawEvent hh S A r z (clipped q z k)) := by
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine (rare.add rare).mono fun z k pos ↦ ?_
  let j := clipped q z k
  have bound := Replay.signed_of_eq (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (r z j) (p z j)
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z)
    (fun t run ↦ (same z j (clipped_pos q z pos) (clipped_le q z k) t run).symm)
  simp only [magnitude,rawEvent]
  rw [← raw_event_height (Varying.positive q) hh S (enough q) room p A z j,
    ← raw_event_height (Varying.positive q) hh S (enough q) room r A z j]
  exact bound

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

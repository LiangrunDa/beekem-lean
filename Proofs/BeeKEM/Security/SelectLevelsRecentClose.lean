module

public import Proofs.BeeKEM.Security.SelectLevelsRecentFamily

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

namespace EditBudget

variable {R : Nat → Nat} (D : EditBudget q R) (pm : PolyBound m) (pq : PolyBound q)
    {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (sparse : Sparse S)
include pm pq room ok sparse

section

variable (T : FlexCase P bits m q)
    (tests : Checks S q (flexNear D (zeroRef m q) (.full R) S T))
include tests

theorem flex_gap_close :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (memberGap R T.d) z (clipped q z k)) := by
  refine close_trans (D.flex_near (zeroRef m q) (.full R) T pm pq room sparse ok tests) ?_
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine (rare.add rare).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := TracePlan.gap_error (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)
    (R z) (Actor.tagged_limit (fix T.player 0) z) (space q z)
  have eq := flex_event_height (Varying.positive q) hh S (enough q) room
    ((zeroRef m q).pending (.full R) T.d) T z j
  simp only [magnitude,flexEvent]
  rw [← eq,← flex_event_height (Varying.positive q) hh S (enough q) room (memberGap R T.d) T z j]
  exact bound

theorem flex_cold_close (few : UniformSmall (flexIrregular hh S T R)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (cold T.d) z (clipped q z k)) := by
  refine close_trans (D.flex_near (zeroRef m q) (.full R) T pm pq room sparse ok tests) ?_
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine ((rare.add rare).add few).mono fun z k pos ↦ ?_
  let j := clipped q z k
  have bound := TracePlan.cold_error (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)
    (R z) (Actor.tagged_limit (fix T.player 0) z) (space q z) (clipped_pos q z pos)
  have eq := flex_event_height (Varying.positive q) hh S (enough q) room
    ((zeroRef m q).pending (.full R) T.d) T z j
  simp only [magnitude,flexEvent,flexIrregular]
  rw [← eq,← flex_event_height (Varying.positive q) hh S (enough q) room (cold T.d) T z j,
    ← flex_event_height (Varying.positive q) hh S (enough q) room (irregular R T.d) T z j]
  exact bound

end

section

variable (A : RawCase P bits m q)
    (tests : Checks S q (rawNear D (zeroRef m q) (.full R) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (nearRoot D (zeroRef m q) (.full R) S A))
include tests extra

theorem raw_gap_close :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (memberGap R A.d) z (clipped q z k)) := by
  refine close_trans (D.raw_near (zeroRef m q) (.full R) A pm pq room sparse ok tests extra) ?_
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine (rare.add rare).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := TracePlan.gap_error (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)
    (R z) (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z)
  have eq := raw_event_height (Varying.positive q) hh S (enough q) room
    ((zeroRef m q).pending (.full R) A.d) A z j
  simp only [magnitude,rawEvent]
  rw [← eq,← raw_event_height (Varying.positive q) hh S (enough q) room (memberGap R A.d) A z j]
  exact bound

theorem raw_cold_close (few : UniformSmall (rawIrregular hh S A R)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (cold A.d) z (clipped q z k)) := by
  refine close_trans (D.raw_near (zeroRef m q) (.full R) A pm pq room sparse ok tests extra) ?_
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine ((rare.add rare).add few).mono fun z k pos ↦ ?_
  let j := clipped q z k
  have bound := TracePlan.cold_error (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)
    (R z) (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z) (clipped_pos q z pos)
  have eq := raw_event_height (Varying.positive q) hh S (enough q) room
    ((zeroRef m q).pending (.full R) A.d) A z j
  simp only [magnitude,rawEvent,rawIrregular]
  rw [← eq,← raw_event_height (Varying.positive q) hh S (enough q) room (cold A.d) A z j,
    ← raw_event_height (Varying.positive q) hh S (enough q) room (irregular R A.d) A z j]
  exact bound

end

end EditBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

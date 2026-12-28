module

public import Proofs.BeeKEM.Security.SelectLevelsTraceBand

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

structure TraceBudget (q : Nat → Nat) where
  radius : Nat → Nat
  mask : Budgeted q radius
  limit : Nat → Nat
  positive : ∀ z, 0 < limit z
  budget : PolyBound limit

def TraceBudget.guide (D : TraceBudget q) (m : Nat → Nat) : RankGuide m q :=
  { D.mask.guide m with limit := D.limit, positive := D.positive, budget := D.budget }

def TraceBudget.missing (D : TraceBudget q) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ TracePlan.missing (Varying.positive q z) (D.radius z) (D.limit z) k (d z).2.2.1

def overdue (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ TracePlan.expired (Varying.positive q z) k (d z).2.2.1

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (D : TraceBudget q) {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (T : FlexCase P bits m q) (A : RawCase P bits m q)
    (pm : PolyBound m) (pq : PolyBound q) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (sparse : Sparse S) (ok : S.Fast)

include room

theorem TraceBudget.flex_missing_eq (z k : Nat) (pos : 0 < k) :
    flexEvent hh S T ((D.guide m).pending T.d) z k = flexEvent hh S T (D.missing T.d) z k := by
  simp only [flexEvent]
  rw [← flex_event_height (Varying.positive q) hh S (enough q) room ((D.guide m).pending T.d) T z k,
    ← flex_event_height (Varying.positive q) hh S (enough q) room (D.missing T.d) T z k]
  exact congrArg diff (TracePlan.missing_eq (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)
    (D.radius z) (D.limit z) pos)

include pm pq sparse ok in
theorem TraceBudget.flex_close
    (tests : Checks S q (flexRanked (D.guide m) S T)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (D.missing T.d) z (clipped q z k)) := by
  have close := (D.guide m).flex_ranked (hh := hh) T pm pq room sparse ok tests
  unfold Residual.Close at close
  refine close.mono fun z k pos ↦ ?_
  simp only [magnitude,D.flex_missing_eq T room z _ (clipped_pos q z pos),le_refl]

include pm pq sparse in
theorem flex_overdue_close :
    Residual.Close (fun z k ↦ flexEvent hh S T (denied T.d) z (clipped q z k))
      (fun z k ↦ flexEvent hh S T (overdue T.d) z (clipped q z k)) := by
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine (rare.add rare).mono fun z k pos ↦ ?_
  let j := clipped q z k
  have bound := TracePlan.expired_error (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)
    (Actor.tagged_limit (fix T.player 0) z) (space q z) (clipped_pos q z pos)
  simp only [magnitude,flexEvent]
  rw [← flex_event_height (Varying.positive q) hh S (enough q) room (denied T.d) T z j,
    ← flex_event_height (Varying.positive q) hh S (enough q) room (overdue T.d) T z j,abs_sub_comm]
  exact bound

theorem TraceBudget.raw_missing_eq (z k : Nat) (pos : 0 < k) :
    rawEvent hh S A ((D.guide m).pending A.d) z k = rawEvent hh S A (D.missing A.d) z k := by
  simp only [rawEvent]
  rw [← raw_event_height (Varying.positive q) hh S (enough q) room ((D.guide m).pending A.d) A z k,
    ← raw_event_height (Varying.positive q) hh S (enough q) room (D.missing A.d) A z k]
  exact congrArg diff (TracePlan.missing_eq (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)
    (D.radius z) (D.limit z) pos)

include pm pq sparse ok in
theorem TraceBudget.raw_close
    (tests : Checks S q (rawRanked (D.guide m) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (rankedRoot (D.guide m) S A)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (D.missing A.d) z (clipped q z k)) := by
  have close := (D.guide m).raw_ranked (hh := hh) A pm pq room sparse ok tests extra
  unfold Residual.Close at close
  refine close.mono fun z k pos ↦ ?_
  simp only [magnitude,D.raw_missing_eq A room z _ (clipped_pos q z pos),le_refl]

include pm pq sparse in
theorem raw_overdue_close :
    Residual.Close (fun z k ↦ rawEvent hh S A (denied A.d) z (clipped q z k))
      (fun z k ↦ rawEvent hh S A (overdue A.d) z (clipped q z k)) := by
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine (rare.add rare).mono fun z k pos ↦ ?_
  let j := clipped q z k
  have bound := TracePlan.expired_error (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z) (clipped_pos q z pos)
  simp only [magnitude,rawEvent]
  rw [← raw_event_height (Varying.positive q) hh S (enough q) room (denied A.d) A z j,
    ← raw_event_height (Varying.positive q) hh S (enough q) room (overdue A.d) A z j,abs_sub_comm]
  exact bound

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyLong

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

def zeroRef (m q : Nat → Nat) : References m q where
  width _ := 1
  poly := PolyBound.const 1
  table z _ := Replay.Nearby.origin (m z) (q z) (height q z)

def early (R : Nat → Nat) (d : Target.Selectors m q) :=
  ∀ z, (d z).2.2.1.val+1 ≤ R z

def longHistory (R : Nat → Nat) (d : Target.Selectors m q) (z k : Nat) :
    Transcript (User (m z)) → Prop :=
  Replay.Nearby.Long (q z) (height q z) k (R z) (d z).2.2.1

variable {R : Nat → Nat} (D : EditBudget q R) (pm : PolyBound m) (pq : PolyBound q)
variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexLong (R : Nat → Nat) (z k : Nat) :=
  let j := clipped q z k
  Replay.mass (Groups.originalRate (q := q z) (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (S.S z) (fun _ ↦ longHistory R T.d z j))

theorem flexLong_zero (short : early R T.d) :
    UniformSmall (flexLong S T R) := by
  refine ⟨_,Negligible.zero,fun z k _ ↦ ?_⟩
  exact (Replay.Nearby.long_zero (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (clipped q z k) (flexPlayer T.player 0 z) (T.d z).2.2.1
    (S.S z) (short z)).le

noncomputable def rawLong (R : Nat → Nat) (z k : Nat) :=
  let j := clipped q z k
  Replay.mass (Groups.originalRate (q := q z) (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (fun _ ↦ longHistory R A.d z j))

theorem rawLong_zero (short : early R A.d) :
    UniformSmall (rawLong S A R) := by
  refine ⟨_,Negligible.zero,fun z k _ ↦ ?_⟩
  exact (Replay.Nearby.long_zero (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1
    (S.S z) (short z)).le

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

namespace EditBudget

variable (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (sparse : Sparse S)
include room sparse pm pq

theorem flex_history_miss (few : UniformSmall (flexLong S T R)) :
    Residual.Close (flexMiss (D.plans (zeroRef m q) (.full R) T.d)
      (Varying.positive q) S T.d T.player)
      (fun z k ↦ flexEvent hh S T (denied T.d) z (clipped q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine ((rare.add rare).add few).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := Replay.Nearby.history_error (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)
    (Actor.tagged_limit (fix T.player 0) z) (space q z) ⟨T.d z,rfl,T.before z 0⟩
    (D.rich_at (zeroRef m q) (.full R) z j)
  have eq := flex_event_height (Varying.positive q) hh S (enough q) room (denied T.d) T z j
  simp only [magnitude,flexEvent]
  rw [← eq]
  exact bound

theorem raw_history_miss (few : UniformSmall (rawLong S A R)) :
    Residual.Close (rawMiss (D.plans (zeroRef m q) (.full R) A.d)
      (Varying.positive q) S A.d A.player)
      (fun z k ↦ rawEvent hh S A (denied A.d) z (clipped q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine ((rare.add rare).add few).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := Replay.Nearby.history_error (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z) ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩
    (D.rich_at (zeroRef m q) (.full R) z j)
  have eq := raw_event_height (Varying.positive q) hh S (enough q) room (denied A.d) A z j
  simp only [magnitude,rawEvent]
  rw [← eq]
  exact bound

end EditBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

module

public import Proofs.BeeKEM.Security.SelectLevelsCapacityRate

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

def Budgeted.guide {R : Nat → Nat} (D : Budgeted q R) (m : Nat → Nat) : RankGuide m q where
  width _ := 1
  poly := PolyBound.const 1
  table z _ := Replay.Ranked.origin (m z) (q z) (height q z)
  radius := R
  mask := D
  threshold := .full R
  limit z := Replay.Ranked.amount (R z)
  positive _ := Nat.pow_pos (by decide)
  budget := by
    have pb := Cover.log_iff.mp D.logarithmic
    convert pb.mul pb using 1
    funext z
    rw [Replay.Ranked.amount,Nat.mul_comm,pow_mul,sq]

def Budgeted.atNeed (few : Cover.Logarithmic (Cover.need q)) : Budgeted q (Cover.need q) where
  bias _ := 1
  enough z := (Nat.one_mul _).ge
  poly := by
    obtain ⟨c,l,le⟩ := Phase.Learning.BatchFit.Many.Meter.pow_poly (Cover.log_iff.mp few) 3
    refine ⟨c,l,fun z hz ↦ le_trans ?_ (le z hz)⟩
    dsimp only [Biased.factor]
    rw [← pow_mul,Nat.mul_comm (Cover.need q z) 3,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 6 ≤ 2^3) (Cover.need q z)

def withinRadius (R : Nat → Nat) (d : Target.Selectors m q) :=
  ∀ z, min ((d z).2.2.1.val+1) (q z-1) ≤ R z

def crowded (R : Nat → Nat) (d : Target.Selectors m q) (z k : Nat) :
    Transcript (User (m z)) → Prop :=
  Replay.Ranked.Crowded (q z) (height q z) k (R z) (d z).2.2.1

variable {R : Nat → Nat} (D : Budgeted q R) (pm : PolyBound m) (pq : PolyBound q)
variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexCrowded (R : Nat → Nat) (z k : Nat) :=
  let j := clipped q z k
  Replay.mass (Groups.originalRate (q := q z) (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (S.S z) (fun _ ↦ crowded R T.d z j))

theorem flexCrowded_zero (short : withinRadius R T.d) :
    UniformSmall (flexCrowded S T R) := by
  refine ⟨_,Negligible.zero,fun z k _ ↦ ?_⟩
  exact (Replay.Ranked.crowded_zero (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (clipped q z k) (flexPlayer T.player 0 z) (T.d z).2.2.1
    (S.S z) (short z)).le

noncomputable def rawCrowded (R : Nat → Nat) (z k : Nat) :=
  let j := clipped q z k
  Replay.mass (Groups.originalRate (q := q z) (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (fun _ ↦ crowded R A.d z j))

theorem rawCrowded_zero (short : withinRadius R A.d) :
    UniformSmall (rawCrowded S A R) := by
  refine ⟨_,Negligible.zero,fun z k _ ↦ ?_⟩
  exact (Replay.Ranked.crowded_zero (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1
    (S.S z) (short z)).le

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

namespace Budgeted

variable (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (sparse : Sparse S)
include room sparse pm pq

theorem flex_capacity_miss (few : UniformSmall (flexCrowded S T R)) :
    Residual.Close (flexMiss ((D.guide m).plans T.d)
      (Varying.positive q) S T.d T.player)
      (fun z k ↦ flexEvent hh S T (denied T.d) z (clipped q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine ((rare.add rare).add few).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := Replay.Ranked.capacity_error (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)
    (Actor.tagged_limit (fix T.player 0) z) (space q z) ⟨T.d z,rfl,T.before z 0⟩
    ((D.guide m).rich_at T.d z j)
  have eq := flex_event_height (Varying.positive q) hh S (Family.enough q) room (denied T.d) T z j
  simp only [magnitude,flexEvent]
  rw [← eq]
  exact bound

theorem raw_capacity_miss (few : UniformSmall (rawCrowded S A R)) :
    Residual.Close (rawMiss ((D.guide m).plans A.d)
      (Varying.positive q) S A.d A.player)
      (fun z k ↦ rawEvent hh S A (denied A.d) z (clipped q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rare := repeats_small S pm pq (poly_height pq) sparse
  refine ((rare.add rare).add few).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have bound := Replay.Ranked.capacity_error (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (space q z) ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩
    ((D.guide m).rich_at A.d z j)
  have eq := raw_event_height (Varying.positive q) hh S (Family.enough q) room (denied A.d) A z j
  simp only [magnitude,rawEvent]
  rw [← eq]
  exact bound

end Budgeted

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

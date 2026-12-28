module

public import Proofs.BeeKEM.Security.SelectLevelsRetentionBand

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

structure RetentionPlan (m q : Nat → Nat) where
  radius : Nat → Nat
  pay : EditBudget q radius
  refs : References m q
  bound : Threshold radius

namespace RetentionPlan

variable (C : RetentionPlan m q)

def remaining (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    TracePlan.Band i k t (Retention.threshold (C.refs.table z k)
      (Varying.positive q z) (C.bound.val z k) i t)

theorem same (d : Target.Selectors m q) :
    RealIff q (C.refs.pending C.bound d) (C.remaining d) :=
  fun z k pos _ _ run ↦ Retention.interval_iff (C.refs.table z k)
    (Varying.positive q z) run.log pos

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (sparse : Sparse S)
include pm pq room ok sparse

section
variable (T : FlexCase P bits m q)
    (tests : Checks S q (flexNear C.pay C.refs C.bound S T))
include tests

theorem flex_close :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (C.remaining T.d) z (clipped q z k)) :=
  close_trans (C.pay.flex_near C.refs C.bound T pm pq room sparse ok tests)
    ((C.same T.d).flex_close pm pq room sparse T)

theorem flex_iff :
    UniformSmall (flexKI S hh T.player) ↔
      WindowSmall q (flexEvent hh S T (C.remaining T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,(C.flex_close pm pq room ok sparse T tests).iff_small,window_iff]

end

section
variable (A : RawCase P bits m q)
    (tests : Checks S q (rawNear C.pay C.refs C.bound S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (nearRoot C.pay C.refs C.bound S A))
include tests extra

theorem raw_close :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (C.remaining A.d) z (clipped q z k)) :=
  close_trans (C.pay.raw_near C.refs C.bound A pm pq room sparse ok tests extra)
    ((C.same A.d).raw_close pm pq room sparse A)

theorem raw_iff :
    UniformSmall (rawKI S hh A.player q) ↔
      WindowSmall q (rawEvent hh S A (C.remaining A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,(C.raw_close pm pq room ok sparse A tests extra).iff_small,window_iff]

end

end RetentionPlan

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

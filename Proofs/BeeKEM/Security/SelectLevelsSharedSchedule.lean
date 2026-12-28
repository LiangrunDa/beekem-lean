module

public import Proofs.BeeKEM.Security.SelectLevelsSharedGames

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

open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room ok

open Attention (noEdit)

section
variable (T : FlexCase P bits m q) (D : Sharing.Schedule m q)

noncomputable def flexSharedMenu (pq : PolyBound q) (S : Setup P bits) (T : FlexCase P bits m q)
    (D : Sharing.Schedule m q) :=
  flexNear (EditBudget.fixed pq 0) (Sharing.plans T.d D) noEdit S T

theorem flex_schedule_close {p : PublicEvent m} (sparse : ActiveSparse S)
    (tests : Checks S q (flexSharedMenu pq S T D))
    (sub : RealSub q (Attention.eligible T.d) p)
    (few : SmallOn bits (flexMass hh S T (Sharing.missing T.d p D))) :
    Residual.Close (totalFlex hh S T.player) (fun z k ↦ flexEvent hh S T (overdue T.d) z (clipped q z k)) :=
  flex_active_close pm pq room sparse ok (EditBudget.fixed pq 0)
    (Sharing.plans T.d D) noEdit T tests (Sharing.between T.d D sub) few

theorem flex_shared_schedule (sparse : ActiveSparse S)
    (tests : Checks S q (flexSharedMenu pq S T D))
    (few : SmallOn bits (flexMass hh S T (Sharing.missing T.d (Shapes.needs T.d) D))) :
    UniformSmall (flexKI S hh T.player) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have close := flex_schedule_close pm pq room ok T D sparse tests (Sharing.eligible_sub T.d) few
  rw [Phase.Private.flex_eq,close.iff_small,window_iff]
  exact flex_of_on T ((Sharing.overdue_sub T.d D).flex_on pm pq room sparse T few)

end

section
variable (A : RawCase P bits m q) (D : Sharing.Schedule m q)

noncomputable def rawSharedMenu (pq : PolyBound q) (S : Setup P bits) (A : RawCase P bits m q)
    (D : Sharing.Schedule m q) :=
  rawNear (EditBudget.fixed pq 0) (Sharing.plans A.d D) noEdit S A

noncomputable def sharedRoot (pq : PolyBound q) (S : Setup P bits) (A : RawCase P bits m q)
    (D : Sharing.Schedule m q) :=
  nearRoot (EditBudget.fixed pq 0) (Sharing.plans A.d D) noEdit S A

theorem raw_schedule_close {p : PublicEvent m} (sparse : ActiveSparse S)
    (tests : Checks S q (rawSharedMenu pq S A D))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (sharedRoot pq S A D))
    (sub : RealSub q (Attention.eligible A.d) p)
    (few : SmallOn bits (rawMass hh S A (Sharing.missing A.d p D))) :
    Residual.Close (totalRaw m q h hh S A.player) (fun z k ↦ rawEvent hh S A (overdue A.d) z (clipped q z k)) :=
  raw_active_close pm pq room sparse ok (EditBudget.fixed pq 0)
    (Sharing.plans A.d D) noEdit A tests extra (Sharing.between A.d D sub) few

theorem raw_shared_schedule (sparse : ActiveSparse S)
    (tests : Checks S q (rawSharedMenu pq S A D))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (sharedRoot pq S A D))
    (few : SmallOn bits (rawMass hh S A (Sharing.missing A.d (Shapes.needs A.d) D))) :
    UniformSmall (rawKI S hh A.player q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have close := raw_schedule_close pm pq room ok A D sparse tests extra (Sharing.eligible_sub A.d) few
  rw [Phase.Private.raw_eq,close.iff_small,window_iff]
  exact raw_of_on A ((Sharing.overdue_sub A.d D).raw_on pm pq room sparse A few)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

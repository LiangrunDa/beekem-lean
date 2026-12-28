module

public import Proofs.BeeKEM.Security.SelectLevelsPinnedTransfer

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

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

open Registration

variable (pm : PolyBound m) (pq : PolyBound q)
variable (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (sparse : ActiveSparse S)

include room ok sparse

theorem flex_player (late : FlexLate pm pq hh S) (thin : FlexThin pm pq hh S)
    (T : FlexCase P bits m q) (tests : ∀ b, Checks S q (flexGreedy pq hh S T b)) :
    UniformSmall (flexKI S hh T.player) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  refine approximate ?_ (flex_precise pm pq thin T)
  intro b
  have near := flex_catalog_close (hh := hh) pm pq room ok sparse
    (Attention.sweep (flexLaw hh S T) T.d b) T (tests b)
  have same := (thin_iff pm pq (flexLaw hh S T) T.d b).flex_active
    (hh := hh) pm pq room sparse T
  exact close_trans (drop (flex_late pm pq room sparse late T) near) same.symm

theorem raw_player (late : RawLate pm pq hh S) (thin : RawThin pm pq hh S)
    (A : RawCase P bits m q) (tests : ∀ b, Checks S q (rawGreedy pq hh S A b))
    (extra : ∀ b, RandomBits.Unary.Root S.S S.T q S.e (greedyRoot pq hh S A b)) :
    UniformSmall (rawKI S hh A.player q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  refine approximate ?_ (raw_precise pm pq thin A)
  intro b
  have near := raw_catalog_close (hh := hh) pm pq room ok sparse
    (Attention.sweep (rawLaw hh S A) A.d b) A (tests b) (extra b)
  have same := (thin_iff pm pq (rawLaw hh S A) A.d b).raw_active
    (hh := hh) pm pq room sparse A
  exact close_trans (drop (raw_late pm pq room sparse late A) near) same.symm

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

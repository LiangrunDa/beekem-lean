module

public import Proofs.BeeKEM.Security.SelectLevelsHeightWallet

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

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}

theorem flex_test_close (F : FlexCase P bits m q → Amount)
    (close : ∀ T, Residual.Close (totalFlex hh S T.player) (fun z k ↦ F T z (clipped q z k))) :
    Target.FlexTest hh S m q ↔ ∀ T, WindowSmall q (F T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have eq (T : FlexCase P bits m q) : UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (F T) := by
    rw [Phase.Private.flex_eq, (close T).iff_small, window_iff]
  constructor
  · exact fun all T ↦ (eq T).mp (all T.d T.player T.fast T.before)
  intro all d σ T fast before
  exact (eq ⟨σ,d,T,fast,before⟩).mpr (all _)

theorem raw_test_close (F : RawCase P bits m q → Amount)
    (close : ∀ A, Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ F A z (clipped q z k))) :
    Target.RawTest hh S m q ↔ ∀ A, WindowSmall q (F A) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have eq (A : RawCase P bits m q) :
      UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (F A) := by
    rw [Phase.Private.raw_eq, (close A).iff_small, window_iff]
  constructor
  · exact fun all A ↦ (eq A).mp (all A.d A.player A.fast A.before)
  intro all d σ A fast before
  exact (eq ⟨σ,d,A,fast,before⟩).mpr (all _)

variable (pm : PolyBound m) (pq : PolyBound q) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (ph : PolyBound h) (small : Negligible S.honestError) (R : Nat)

include pm pq room ok

section
variable (secure : Paper.Menu.Core S q reveal (flexWallet (.cuts pm pq R) (Varying.positive q) S))
include secure

theorem flex_pending_close (T : FlexCase P bits m q) :
    Residual.Close (totalFlex hh S T.player) (fun z k ↦ flexPending R hh S T z (clipped q z k)) := by
  rw [← flex_pending_eq pm pq R hh S T]
  exact flex_wallet_close pm pq room ok _ _ (Checks.of_core secure T)

theorem flex_pending_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q, WindowSmall q (flexPending R hh S T) :=
  flex_test_close _ (flex_pending_close pm pq room ok R secure)

include ph small in
theorem flex_pending :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q, WindowSmall q (flexPending R hh S T) :=
  (Target.flex_all pm ok.bits pq ph room small).trans (flex_pending_test pm pq room ok R secure)

end

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.cuts pm pq R) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.cuts pm pq R) (Varying.positive q) S A))
include secure extra

theorem raw_pending_close (A : RawCase P bits m q) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawPending R hh S A z (clipped q z k)) := by
  rw [← raw_pending_eq pm pq R hh S A]
  exact raw_wallet_close pm pq room ok _ _ (Checks.of_core secure A) (extra A)

theorem raw_pending_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q, WindowSmall q (rawPending R hh S A) :=
  raw_test_close _ (raw_pending_close pm pq room ok R secure extra)

include ph small in
theorem raw_pending :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q, WindowSmall q (rawPending R hh S A) :=
  (Target.raw_all pm ok.bits pq ph room small).trans (raw_pending_test pm pq room ok R secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

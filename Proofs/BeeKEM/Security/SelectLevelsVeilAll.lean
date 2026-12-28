module

public import Proofs.BeeKEM.Security.SelectLevelsVeilSingle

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

section
variable (secure : Paper.Menu.Core S q reveal (flexWallet (.initial m q) (Varying.positive q) S))
include secure

theorem flex_of_single (T : FlexCase P bits m q)
    (each : Single (flexGap hh S T) q) : UniformSmall (flexKI S hh T.player) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  refine Single.transfer pq each ?_ (fun z k ↦ flex_finish hh S z k T)
    (fun z k ↦ flex_cap hh S z k T)
  simpa only [flex_begin] using flex_quiet (hh := hh) pm pq room ok secure T

theorem flex_single_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q, Single (flexGap hh S T) q := by
  constructor
  · exact fun all T ↦ single_of_all pq fun u ↦ flex_all T u pq all
  intro each d σ B fast before
  let T : FlexCase P bits m q := ⟨σ,d,B,fast,before⟩
  exact flex_of_single pm pq room ok secure T (each T)

include ph small in
theorem flex_single_all :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q, Single (flexGap hh S T) q :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_single_test pm pq room ok secure)

end

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.initial m q) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.initial m q) (Varying.positive q) S A))
include secure extra

theorem raw_of_single (A : RawCase P bits m q)
    (each : Single (rawGap hh S A) q) : UniformSmall (rawKI S hh A.player q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  refine Single.transfer pq each ?_ (fun z k ↦ raw_finish hh S z k A)
    (fun z k ↦ raw_cap hh S z k A)
  simpa only [raw_begin] using raw_quiet (hh := hh) pm pq room ok secure extra A

theorem raw_single_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q, Single (rawGap hh S A) q := by
  constructor
  · exact fun all A ↦ single_of_all pq fun u ↦ raw_all A u pq all
  intro each d σ B fast before
  let A : RawCase P bits m q := ⟨σ,d,B,fast,before⟩
  exact raw_of_single pm pq room ok secure extra A (each A)

include ph small in
theorem raw_single_all :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q, Single (rawGap hh S A) q :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_single_test pm pq room ok secure extra)

end

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeySecure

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

namespace Distinct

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

theorem flex_test :
    Target.FlexTest hh S m q ↔
      ∀ T : FlexCase P bits m q, Single (flexValue hh S T.player) q := by
  constructor
  · exact fun all T ↦ flex_needed pm pq ok (PolyBound.const 0) all T.fast
  intro each d σ B fast before
  exact flex_ki pm pq room ok (PolyBound.const 0) secure fast
    (each ⟨σ,d,B,fast,before⟩)

theorem flex_arbitrary :
    Target.FlexTest hh S m q ↔ ∀ {r : Nat → Nat}, PolyBound r →
      ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r), FlexFast T →
        Single (flexValue hh S T) q := by
  refine ⟨fun all {_} pr {_} _ fast ↦ flex_needed pm pq ok pr all fast,fun each ↦ ?_⟩
  exact (flex_test pm pq room ok secure).mpr fun T ↦
    each (PolyBound.const 0) _ T.fast

include ph small in
theorem flex_all :
    FlexAll hh S m q ↔
      ∀ T : FlexCase P bits m q, Single (flexValue hh S T.player) q :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_test pm pq room ok secure)

include ph small in
theorem flex_variation :
    FlexAll hh S m q ↔
      ∀ T : FlexCase P bits m q, WindowSmall q (variation (flexValue hh S T.player) q) :=
  (flex_all pm pq ph room ok small secure).trans (forall_congr' fun _ ↦ variation_iff pq)

end

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.initial m q) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.initial m q) (Varying.positive q) S A))
include secure extra

theorem raw_test :
    Target.RawTest hh S m q ↔
      ∀ A : RawCase P bits m q, Single (rawValue hh S q A.player) q := by
  constructor
  · exact fun all A ↦ raw_needed pm pq ok (PolyBound.const 0) all A.fast
  intro each d σ B fast before
  exact raw_ki pm pq room ok (PolyBound.const 0) secure extra fast
    (each ⟨σ,d,B,fast,before⟩)

theorem raw_arbitrary :
    Target.RawTest hh S m q ↔ ∀ {r : Nat → Nat}, PolyBound r →
      ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r), RawFast q A →
        Single (rawValue hh S q A) q := by
  refine ⟨fun all {_} pr {_} _ fast ↦ raw_needed pm pq ok pr all fast,fun each ↦ ?_⟩
  exact (raw_test pm pq room ok secure extra).mpr fun A ↦
    each (PolyBound.const 0) _ A.fast

include ph small in
theorem raw_all :
    RawAll hh S m q ↔
      ∀ A : RawCase P bits m q, Single (rawValue hh S q A.player) q :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_test pm pq room ok secure extra)

include ph small in
theorem raw_variation :
    RawAll hh S m q ↔
      ∀ A : RawCase P bits m q, WindowSmall q (variation (rawValue hh S q A.player) q) :=
  (raw_all pm pq ph room ok small secure extra).trans (forall_congr' fun _ ↦ variation_iff pq)

end

end Distinct

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

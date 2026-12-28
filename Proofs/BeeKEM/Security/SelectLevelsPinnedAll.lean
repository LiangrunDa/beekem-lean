module

public import Proofs.BeeKEM.Security.SelectLevelsPinnedClose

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

section
variable
    (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
      flexGreedy pq hh S x.1 x.2))
include secure

theorem flex_pinned_test :
    Target.FlexTest hh S m q ↔ Pinned.FlexLate pm pq hh S ∧ Pinned.FlexThin pm pq hh S := by
  refine ⟨Pinned.flex_necessary pm pq,?_⟩
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  rintro ⟨late,thin⟩ d σ B fast before
  let T : FlexCase P bits m q := ⟨σ,d,B,fast,before⟩
  exact Pinned.flex_player pm pq room ok sparse late thin T
    (fun b ↦ Checks.of_core core (T,b))

include ph small in
theorem flex_pinned :
    FlexAll hh S m q ↔ Pinned.FlexLate pm pq hh S ∧ Pinned.FlexThin pm pq hh S :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_pinned_test pm pq room ok secure)

end

section
variable
    (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
      rawGreedy pq hh S x.1 x.2))
    (extra : ∀ (A : RawCase P bits m q) (b : Nat),
      RandomBits.Unary.Root S.S S.T q S.e (greedyRoot pq hh S A b))
include secure extra

theorem raw_pinned_test :
    Target.RawTest hh S m q ↔ Pinned.RawLate pm pq hh S ∧ Pinned.RawThin pm pq hh S := by
  refine ⟨Pinned.raw_necessary pm pq,?_⟩
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  rintro ⟨late,thin⟩ d σ B fast before
  let A : RawCase P bits m q := ⟨σ,d,B,fast,before⟩
  exact Pinned.raw_player pm pq room ok sparse late thin A
    (fun b ↦ Checks.of_core core (A,b)) (extra A)

include ph small in
theorem raw_pinned :
    RawAll hh S m q ↔ Pinned.RawLate pm pq hh S ∧ Pinned.RawThin pm pq hh S :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_pinned_test pm pq room ok secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

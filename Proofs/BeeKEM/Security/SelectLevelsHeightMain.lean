module

public import Proofs.BeeKEM.Security.SelectLevelsHeightPending
public import Proofs.BeeKEM.Security.SelectLevelsFour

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

theorem short_inside (few : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 3)
    (d : Target.Selectors m q) (p : Nat → Nat → ℝ≥0∞) : Inside d p := by
  obtain ⟨l,late⟩ := few
  intro a
  refine ⟨l,fun z hz hit ↦ ?_⟩
  exact ((late z hz).elim hit.1.ne' (fun b ↦ b.not_gt hit.four)).elim

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)
    (small : Negligible S.honestError)

include pm pq ph room ok small

theorem flex_at_depth :
    FlexAll hh S m q ↔ Target.FlexTest (Varying.positive q) S m q :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_test_height hh (Varying.positive q) S room (enough q))

theorem raw_at_depth :
    RawAll hh S m q ↔ Target.RawTest (Varying.positive q) S m q :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_test_height hh (Varying.positive q) S room (enough q))

theorem flex_grouped {pick : FlexChoice P bits m q} (fit : FlexFits (Varying.positive q) S pick)
    (secure : Paper.Menu.Core S q reveal (flexDirectory (Varying.positive q) S pick)) :
    FlexAll hh S m q :=
  (flex_at_depth pm pq ph room ok small).mpr
    (flex_paper_test pm pq (poly_height pq) (space q) ok fit secure)

theorem raw_grouped {pick : RawChoice P bits m q} (fit : RawFits (Varying.positive q) S pick)
    (extra : RootSecurity (Varying.positive q) S pick)
    (secure : Paper.Menu.Core S q reveal (rawDirectory (Varying.positive q) S pick)) :
    RawAll hh S m q :=
  (raw_at_depth pm pq ph room ok small).mpr
    (raw_paper_test pm pq (poly_height pq) (space q) ok fit extra secure)

theorem flex_short_family
    (secure : Paper.Menu.Core S q reveal (flexOuter (m := m) (q := q) (Varying.positive q) S))
    (few : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 3) : FlexAll hh S m q :=
  (flex_at_depth pm pq ph room ok small).mpr
    ((flex_inside_test pm pq (poly_height pq) (space q) ok secure).mpr
      fun _ ↦ short_inside few _ _)

theorem raw_short_family
    (secure : Paper.Menu.Core S q reveal (rawOuter (m := m) (q := q) (Varying.positive q) S))
    (extra : ∀ A : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (outerRoot (Varying.positive q) S A))
    (few : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 3) : RawAll hh S m q :=
  (raw_at_depth pm pq ph room ok small).mpr
    ((raw_inside_test pm pq (poly_height pq) (space q) ok secure extra).mpr
      fun _ ↦ short_inside few _ _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

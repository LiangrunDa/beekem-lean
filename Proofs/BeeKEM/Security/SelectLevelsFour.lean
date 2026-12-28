module

public import Proofs.BeeKEM.Security.SelectLevelsInside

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
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Wide.Select.Meter (Classifier)
open Phase.Learning.Meter (Generator)

theorem four_poly (few : ∃ l, ∀ z ≥ l, q z ≤ 3) : PolyBound q := by
  obtain ⟨l,late⟩ := few
  exact ⟨1,max l 3,fun z hz ↦ by rw [pow_one]; exact
    (late z (max_le_iff.mp hz).1).trans (max_le_iff.mp hz).2⟩

theorem four_inside (few : ∃ l, ∀ z ≥ l, q z ≤ 3)
    (d : Target.Selectors m q) (p : Nat → Nat → ℝ≥0∞) : Inside d p := by
  obtain ⟨l,late⟩ := few
  exact fun _ ↦ ⟨l,fun z hz hit ↦ ((late z hz).not_gt hit.four).elim⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (small : Negligible S.honestError)
include pm ph room ok

section
variable (secure : Paper.Menu.Core S q reveal (flexOuter (m := m) (q := q) hh S))
include secure

include pq in
theorem flex_inside_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      Inside T.d (flexKI S hh T.player) := by
  have eq (T : FlexCase P bits m q) :=
    flex_inside_iff hh S T room pm pq ph ok (Checks.of_core secure T)
  constructor
  · exact fun all T ↦ (eq T).mp (all T.d T.player T.fast T.before)
  intro all d σ A fast before
  let T : FlexCase P bits m q := ⟨σ,d,A,fast,before⟩
  exact (eq T).mpr (all T)

include small

include pq in
theorem flex_inside :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      Inside T.d (flexKI S hh T.player) :=
  (Target.flex_all pm ok.bits pq ph (fun z ↦ (room z).le) small).trans
    (flex_inside_test pm pq ph room ok secure)

theorem flex_four (few : ∃ l, ∀ z ≥ l, q z ≤ 3) : FlexAll hh S m q :=
  (flex_inside pm (four_poly few) ph room ok small secure).mpr fun _ ↦ four_inside few _ _

end

section
variable (secure : Paper.Menu.Core S q reveal (rawOuter (m := m) (q := q) hh S))
    (extra : ∀ A : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e (outerRoot hh S A))
include secure extra

include pq in
theorem raw_inside_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      Inside A.d (rawKI S hh A.player q) := by
  have eq (A : RawCase P bits m q) :=
    raw_inside_iff hh S A room pm pq ph ok (Checks.of_core secure A) (extra A)
  constructor
  · exact fun all A ↦ (eq A).mp (all A.d A.player A.fast A.before)
  intro all d σ B fast before
  let A : RawCase P bits m q := ⟨σ,d,B,fast,before⟩
  exact (eq A).mpr (all A)

include small

include pq in
theorem raw_inside :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      Inside A.d (rawKI S hh A.player q) :=
  (Target.raw_all pm ok.bits pq ph (fun z ↦ (room z).le) small).trans
    (raw_inside_test pm pq ph room ok secure extra)

theorem raw_four (few : ∃ l, ∀ z ≥ l, q z ≤ 3) : RawAll hh S m q :=
  (raw_inside pm (four_poly few) ph room ok small secure extra).mpr fun _ ↦ four_inside few _ _

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

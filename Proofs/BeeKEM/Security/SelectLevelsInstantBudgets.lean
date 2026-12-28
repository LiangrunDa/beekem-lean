module

public import Proofs.BeeKEM.Security.SelectLevelsInstantNarrow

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

namespace Immediate

open Forecast (expanded longer)

open Separation (short_cut)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (pL : PolyBound L) (pos : ∀ z, 0 < L z)
    (pb : PolyBound bits) (ph : PolyBound h) (small : Negligible S.honestError)

include pm pq room

section
variable (one : FlexCheck S m (expanded m q))
include one

include pL pos in
theorem flex_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q, WindowSmall q (flexEvent hh S T (Separation.excess T.d L)) := by
  constructor
  · intro all T
    exact (flex_iff pm pq room pL pos one T).mp (all _ _ T.fast T.before)
  intro tiny a σ B fast before
  let c : FlexCase P bits m q := ⟨σ,a,B,fast,before⟩
  exact (flex_iff pm pq room pL pos one c).mpr (tiny c)

include pL pos pb ph small in
theorem flex_all :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q, WindowSmall q (flexEvent hh S T (Separation.excess T.d L)) :=
  (Target.flex_all pm pb pq ph room small).trans (flex_test pm pq room pL pos one)

theorem flex_small (T : FlexCase P bits m q) (r b : Nat)
    (few : flexSupports hh S T (fun z k t ↦ Screen.Accept k (T.d z).2.2.1.val t →
      FilterBook.Small z r b k (T.d z).2.2.1 t)) :
    UniformSmall (flexKI S hh T.player) := by
  apply flex_support pm pq room (FilterBook.limit_poly pq r b) (FilterBook.limit_pos q r b) one T
  intro z k low high bit ω hit
  have log := Timing.actual_derived (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    k ω (fun _ ↦ bit) (flexPlayer T.player 0 z (Derived.tags ω.1))
    (Derived.transform (S.enc z) (S.decode z))
  exact FilterBook.price_limit log hit (few z k low high bit ω hit)

theorem flex_early (T : FlexCase P bits m q)
    (lo : PolyBound (fun z ↦ 2^((T.d z).2.2.1.val+1))) :
    UniformSmall (flexKI S hh T.player) := by
  apply flex_support pm pq room lo (fun _ ↦ Nat.two_pow_pos _) one T
  intro z k _ _ bit ω hit
  have log := Timing.actual_derived (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    k ω (fun _ ↦ bit) (flexPlayer T.player 0 z (Derived.tags ω.1))
    (Derived.transform (S.enc z) (S.decode z))
  exact FilterBook.by_slot log hit

end

section
variable (one : RawCheck S m (expanded m q))
include one

include pL pos in
theorem raw_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q, WindowSmall q (rawEvent hh S A (Separation.excess A.d L)) := by
  constructor
  · intro all A
    exact (raw_iff pm pq room pL pos one A).mp (all _ _ A.fast A.before)
  intro tiny a σ B fast before
  let c : RawCase P bits m q := ⟨σ,a,B,fast,before⟩
  exact (raw_iff pm pq room pL pos one c).mpr (tiny c)

include pL pos pb ph small in
theorem raw_all :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q, WindowSmall q (rawEvent hh S A (Separation.excess A.d L)) :=
  (Target.raw_all pm pb pq ph room small).trans (raw_test pm pq room pL pos one)

theorem raw_small (A : RawCase P bits m q) (r b : Nat)
    (few : rawSupports hh S A (fun z k t ↦ Screen.Accept k (A.d z).2.2.1.val t →
      FilterBook.Small z r b k (A.d z).2.2.1 t)) :
    UniformSmall (rawKI S hh A.player q) := by
  apply raw_support pm pq room (FilterBook.limit_poly pq r b) (FilterBook.limit_pos q r b) one A
  intro z k low high bit ω hit
  have log := Timing.actual_derived (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    k ω (fun _ ↦ bit) (rawPlayer q A.player 0 z)
    Data.unchanged
  exact FilterBook.price_limit log hit (few z k low high bit ω hit)

theorem raw_early (A : RawCase P bits m q)
    (lo : PolyBound (fun z ↦ 2^((A.d z).2.2.1.val+1))) :
    UniformSmall (rawKI S hh A.player q) := by
  apply raw_support pm pq room lo (fun _ ↦ Nat.two_pow_pos _) one A
  intro z k _ _ bit ω hit
  have log := Timing.actual_derived (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    k ω (fun _ ↦ bit) (rawPlayer q A.player 0 z)
    Data.unchanged
  exact FilterBook.by_slot log hit

end

omit pq room

include pq room in
theorem flex_short (one : FlexCheck S m (expanded m q)) (size : PolyBound (fun z ↦ 2^(q z+1))) :
    Target.FlexTest hh S m q := by
  intro a σ B fast before
  exact flex_early pm pq room one ⟨σ,a,B,fast,before⟩ (short_cut size a)

include pb ph pq room small in
theorem flex_short_all (one : FlexCheck S m (expanded m q)) (size : PolyBound (fun z ↦ 2^(q z+1))) :
    FlexAll hh S m q :=
  (Target.flex_all pm pb pq ph room small).mpr (flex_short pm pq room one size)

include pb pL pos small in
theorem flex_budgets :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → FlexCheck S m q) ∧
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ T : FlexCase P bits m q,
        WindowSmall q (flexEvent hh S T (Separation.excess T.d L))) := by
  constructor
  · intro all
    have one (q) (pq : PolyBound q) : FlexCheck S m q := by
      intro σ B fast _
      exact (all q pq (Varying.positive q) (poly_height pq) (Family.enough q)
        (PolyBound.const 0) B fast).1.schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)
    exact ⟨one,fun q pq {_} hh ph room ↦
      (flex_all pm pq room pL pos pb ph small (one _ (Forecast.poly pm pq))).mp
        (all q pq hh ph room)⟩
  rintro ⟨one,heavy⟩ q pq h hh ph room
  exact (flex_all pm pq room pL pos pb ph small (one _ (Forecast.poly pm pq))).mpr
    (heavy q pq hh ph room)

include pq room in
theorem raw_short (one : RawCheck S m (expanded m q)) (size : PolyBound (fun z ↦ 2^(q z+1))) :
    Target.RawTest hh S m q := by
  intro a σ B fast before
  exact raw_early pm pq room one ⟨σ,a,B,fast,before⟩ (short_cut size a)

include pb ph pq room small in
theorem raw_short_all (one : RawCheck S m (expanded m q)) (size : PolyBound (fun z ↦ 2^(q z+1))) :
    RawAll hh S m q :=
  (Target.raw_all pm pb pq ph room small).mpr (raw_short pm pq room one size)

include pb pL pos small in
theorem raw_budgets :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → RawCheck S m q) ∧
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ A : RawCase P bits m q,
        WindowSmall q (rawEvent hh S A (Separation.excess A.d L))) := by
  constructor
  · intro all
    have one (q) (pq : PolyBound q) : RawCheck S m q := by
      intro σ B fast _
      exact (all q pq (Varying.positive q) (poly_height pq) (Family.enough q)
        (PolyBound.const 0) B fast).1.schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)
    exact ⟨one,fun q pq {_} hh ph room ↦
      (raw_all pm pq room pL pos pb ph small (one _ (Forecast.poly pm pq))).mp
        (all q pq hh ph room)⟩
  rintro ⟨one,heavy⟩ q pq h hh ph room
  exact (raw_all pm pq room pL pos pb ph small (one _ (Forecast.poly pm pq))).mpr
    (heavy q pq hh ph room)

end Immediate

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

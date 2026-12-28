module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptBound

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

namespace Automatic

open Forecast (expanded longer upper)
open Cost (Tick)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} (b : Forecast.Bounded m) (pm : PolyBound m)
    (pL : PolyBound L) (pos : ∀ z, 0 < L z)
    (pb : PolyBound bits) (small : Negligible S.honestError)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
include pm in
theorem flex_book (all : ∀ q : Nat → Nat, PolyBound q → FlexCheck S m q)
    (pq : PolyBound q) : FlexTables S m q L :=
  fun i d ↦ all _ (Forecast.poly pm pq) (sheet m i d)

include b pb in
theorem flex_books :
    (∀ q : Nat → Nat, PolyBound q → FlexCheck S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → FlexTables S m q (ceiling m q) := by
  constructor
  · exact fun all _ pq ↦ flex_book b.poly all pq
  intro one
  apply (flex_ki b pb).mp
  intro q pq h hh room r pr
  exact (flex_full b.poly pq room (ceiling_poly (b.tables pq)) (one q pq)).all b.poly pb pq pr

include b pb in
theorem flex_directory_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.TaggedKI hh S m q r) ↔
      ∀ q : Nat → Nat, PolyBound q → FlexTables S m q (ceiling m q) :=
  (flex_ki b pb).trans (flex_books b pb)

include b pb small in
theorem flex_directory_equiv :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → FlexTables S m q (ceiling m q) :=
  (flex_equiv b pb small).trans (flex_books b pb)

include pm pL pos pb small in
theorem flex_directory_budgets :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → FlexTables S m q L) ∧
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ T : FlexCase P bits m q,
        WindowSmall q (flexEvent hh S T (Separation.excess T.d L))) := by
  constructor
  · intro all
    obtain ⟨one,tail⟩ := (flex_budgets pm pL pos pb small).mp all
    exact ⟨fun _ pq ↦ flex_book pm one pq,tail⟩
  rintro ⟨one,tail⟩ q pq h hh ph room
  exact (Target.flex_all pm pb pq ph room small).mpr
    ((flex_test pm pq room pL pos (one q pq)).mpr (tail q pq hh ph room))

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
include pm in
theorem raw_book (all : ∀ q : Nat → Nat, PolyBound q → RawCheck S m q)
    (pq : PolyBound q) : RawTables S m q L :=
  fun i d ↦ all _ (Forecast.poly pm pq) (sheet m i d)

include b pb in
theorem raw_books :
    (∀ q : Nat → Nat, PolyBound q → RawCheck S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → RawTables S m q (ceiling m q) := by
  constructor
  · exact fun all _ pq ↦ raw_book b.poly all pq
  intro one
  apply (raw_ki b pb).mp
  intro q pq h hh room r pr
  exact (raw_full b.poly pq room (ceiling_poly (b.tables pq)) (one q pq)).all b.poly pb pq pr

include b pb in
theorem raw_directory_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.PlainKI hh S m q r) ↔
      ∀ q : Nat → Nat, PolyBound q → RawTables S m q (ceiling m q) :=
  (raw_ki b pb).trans (raw_books b pb)

include b pb small in
theorem raw_directory_equiv :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
      ∀ q : Nat → Nat, PolyBound q → RawTables S m q (ceiling m q) :=
  (raw_equiv b pb small).trans (raw_books b pb)

include pm pL pos pb small in
theorem raw_directory_budgets :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → RawTables S m q L) ∧
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ A : RawCase P bits m q,
        WindowSmall q (rawEvent hh S A (Separation.excess A.d L))) := by
  constructor
  · intro all
    obtain ⟨one,tail⟩ := (raw_budgets pm pL pos pb small).mp all
    exact ⟨fun _ pq ↦ raw_book pm one pq,tail⟩
  rintro ⟨one,tail⟩ q pq h hh ph room
  exact (Target.raw_all pm pb pq ph room small).mpr
    ((raw_test pm pq room pL pos (one q pq)).mpr (tail q pq hh ph room))

end Automatic

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

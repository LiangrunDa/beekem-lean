module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptAll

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

open Immediate (Paid Tests)

abbrev Cuts (q : Nat → Nat) := ∀ z, Slot (q z)

noncomputable def sheet (m : Nat → Nat) (i : Cuts q) (d : Separation.Indices q L) : Masks m :=
  fun z ↦ Instant.flags (FilterBook.rule (m z) (i z) (d z))

theorem sheet_eq (i : Cuts q) (d : Separation.Indices q L) (z e : Nat) (x y : User (m z)) :
    sheet m i d z x e = sheet m i d z y e := rfl

theorem sheet_iff (i : Cuts q) (d : Separation.Indices q L) (z e : Nat) (x : User (m z)) :
    sheet m i d z x e = true ↔ e ≤ (i z).val+1 ∧
      Target.slot (q z) (e-1) ∈ FilterBook.book (q z) (L z) (d z) :=
  decide_eq_true_iff

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def FlexTables (S : Setup P bits) (m q L : Nat → Nat) :=
  ∀ (i : Cuts q) (d : Separation.Indices q L), FlexAt S (sheet m i d) (expanded m q)

def RawTables (S : Setup P bits) (m q L : Nat → Nat) :=
  ∀ (i : Cuts q) (d : Separation.Indices q L), RawAt S (sheet m i d) (expanded m q)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {α : Nat → Type} [∀ z, Reserve.Policy (User (m z)) (α z)]
    {T : Tagged P bits m q σ (fun _ ↦ 0)} {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

    {S : Setup P bits} {τ : Nat → Type} (pm : PolyBound m) (pq : PolyBound q)
    (w : Schedule q) (d : ∀ z, α z) (F : Tests m)

include pm pq

theorem flex_apply (one : FlexAt S (fun z ↦ Instant.flags (d z)) (expanded m q))
    (fast : FlexFast T) (paid : Paid q F) (B : Tagged P bits m (expanded m q) τ (fun _ ↦ 0))
    (eq : ∀ z, flexPlayer B 0 z = fun ids ↦ Instant.regular (S.fill z) (d z) (w.win z) (F z)
      (flexPlayer T 0 z (ids ∘ Collect.slot (longer m q z)))) :
    Negligible (fun z ↦ magnitude (totalFlex (Varying.positive (expanded m q)) S B) z 1) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  have tiny := flex_check _ (Forecast.poly pm pq) one
    (Immediate.flex_fast S.fill w d F pm pq paid fast) (by
      intro z ids
      rw [Immediate.flex_player]
      exact Instant.fixed _ _ _ _ _)
  simpa only [Phase.Private.flex_eq,magnitude,Immediate.flex_same w d F (T := T) B eq] using tiny

theorem raw_apply (one : RawAt S (fun z ↦ Instant.flags (d z)) (expanded m q))
    (fast : RawFast q A) (paid : Paid q F) (B : Phase.Private.Original P bits m τ (fun _ ↦ 0))
    (eq : ∀ z, rawPlayer (expanded m q) B 0 z = Instant.regular (S.fill z) (d z) (w.win z) (F z)
      (rawPlayer q A 0 z)) :
    Negligible (fun z ↦ magnitude (totalRaw m (expanded m q) (height (expanded m q)) (Varying.positive (expanded m q)) S B) z 1) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  have tiny := raw_check _ (Forecast.poly pm pq) one
    (Immediate.raw_fast S.fill w d F pm pq paid fast) (by
      intro z
      rw [Immediate.raw_player]
      exact Instant.fixed _ _ _ _ _)
  simpa only [Phase.Private.raw_eq,magnitude,Immediate.raw_same w d F (A := A) B eq] using tiny

variable {hh : ∀ z, 0 < h z} (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (pL : PolyBound L)
include room pL

theorem flex_slots (one : FlexTables S m q L) (T : FlexCase P bits m q) :
    Separation.Entries (Separation.flexRows (L := L) hh S T.d T.player) := by
  intro w d
  let c := fun z ↦ FilterBook.rule (m z) (T.d z).2.2.1 (d z)
  let F : Tests m := fun z ↦ FilterBook.test (m := m z) (T.d z).2.2.1 (w.win z) (d z)
  have paid : Paid q F := ⟨_,FilterBook.fee_poly pm pq pL,fun z ↦ FilterBook.priced _ _ _⟩
  have tiny := flex_apply pm pq w c F
    (one (fun z ↦ (T.d z).2.2.1) d) T.fast paid
    (Separation.tagged S.fill w T.d d T.player) (fun z ↦ Separation.flex_player S.fill w T.d d 0 z)
  simpa only [magnitude,Separation.flex_total hh S room w T.d d T.before] using tiny

theorem raw_slots (one : RawTables S m q L) (A : RawCase P bits m q) :
    Separation.Entries (Separation.rawRows (L := L) hh S A.d A.player) := by
  intro w d
  let c := fun z ↦ FilterBook.rule (m z) (A.d z).2.2.1 (d z)
  let F : Tests m := fun z ↦ FilterBook.test (m := m z) (A.d z).2.2.1 (w.win z) (d z)
  have paid : Paid q F := ⟨_,FilterBook.fee_poly pm pq pL,fun z ↦ FilterBook.priced _ _ _⟩
  have tiny := raw_apply pm pq w c F
    (one (fun z ↦ (A.d z).2.2.1) d) A.fast paid
    (Separation.original S.fill w A.d d A.player) (fun z ↦ Separation.raw_player S.fill w A.d d 0 z)
  simpa only [magnitude,Separation.raw_total hh S room w A.d d A.before] using tiny

end Automatic

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

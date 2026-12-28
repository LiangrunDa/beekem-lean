module

public import Proofs.BeeKEM.Security.SelectLevelsJournalRate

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

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p r : PublicEvent m}

variable {z k : Nat}

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem RealIff.flex_exact (same : RealIff q p r) (T : FlexCase P bits m q)
    (pos : 1 ≤ k) (cap : k ≤ q z+2) :
    flexEvent hh S T p z k = flexEvent hh S T r z k := by
  unfold flexEvent
  rw [Replay.Script.rate (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T.player 0 z) (S.S z) (Actor.tagged_limit (fix T.player 0) z)
    (space q z) (hh z) (same z k pos cap)]

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem RealIff.flex_journal (same : RealIff q p r) (T : FlexCase P bits m q) :
    Residual.Close (fun z k ↦ flexEvent hh S T p z (clipped q z k))
      (fun z k ↦ flexEvent hh S T r z (clipped q z k)) := by
  refine ⟨_,Negligible.zero,fun z k pos ↦ ?_⟩
  simp only [magnitude,same.flex_exact T (clipped_pos q z pos) (clipped_le q z k),
    sub_self,abs_zero,ENNReal.ofReal_zero,le_refl]

theorem RealSub.flex_weight (sub : RealSub q p r) (T : FlexCase P bits m q)
    (pos : 1 ≤ k) (cap : k ≤ q z+2) :
    (flexLaw hh S T z k).value (p z k) ≤ (flexLaw hh S T z k).value (r z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.Script.weight (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T.player 0 z) (S.S z) (Actor.tagged_limit (fix T.player 0) z)
    (space q z) (hh z) (sub z k pos cap)

theorem RealIff.flex_law (same : RealIff q p r) (T : FlexCase P bits m q)
    (pos : 1 ≤ k) (cap : k ≤ q z+2) :
    (flexLaw hh S T z k).value (p z k) = (flexLaw hh S T z k).value (r z k) :=
  le_antisymm
    (RealSub.flex_weight (q := q) (p := p) (r := r)
      (fun z k low high t run ↦ (same z k low high t run).mp) T pos cap)
    (RealSub.flex_weight (q := q) (p := r) (r := p)
      (fun z k low high t run ↦ (same z k low high t run).mpr) T pos cap)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem RealIff.raw_exact (same : RealIff q p r) (A : RawCase P bits m q)
    (pos : 1 ≤ k) (cap : k ≤ q z+2) :
    rawEvent hh S A p z k = rawEvent hh S A r z k := by
  unfold rawEvent
  rw [Replay.Script.rate (S.K z) (S.e z) Data.unchanged
    (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (fun _ ↦ Actor.originals_limit q (fix A.player 0) z)
    (space q z) (hh z) (same z k pos cap)]

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem RealIff.raw_journal (same : RealIff q p r) (A : RawCase P bits m q) :
    Residual.Close (fun z k ↦ rawEvent hh S A p z (clipped q z k))
      (fun z k ↦ rawEvent hh S A r z (clipped q z k)) := by
  refine ⟨_,Negligible.zero,fun z k pos ↦ ?_⟩
  simp only [magnitude,same.raw_exact A (clipped_pos q z pos) (clipped_le q z k),
    sub_self,abs_zero,ENNReal.ofReal_zero,le_refl]

theorem RealSub.raw_weight (sub : RealSub q p r) (A : RawCase P bits m q)
    (pos : 1 ≤ k) (cap : k ≤ q z+2) :
    (rawLaw hh S A z k).value (p z k) ≤ (rawLaw hh S A z k).value (r z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.Script.weight (S.K z) (S.e z) Data.unchanged
    (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (fun _ ↦ Actor.originals_limit q (fix A.player 0) z)
    (space q z) (hh z) (sub z k pos cap)

theorem RealIff.raw_law (same : RealIff q p r) (A : RawCase P bits m q)
    (pos : 1 ≤ k) (cap : k ≤ q z+2) :
    (rawLaw hh S A z k).value (p z k) = (rawLaw hh S A z k).value (r z k) :=
  le_antisymm
    (RealSub.raw_weight (q := q) (p := p) (r := r)
      (fun z k low high t run ↦ (same z k low high t run).mp) A pos cap)
    (RealSub.raw_weight (q := q) (p := r) (r := p)
      (fun z k low high t run ↦ (same z k low high t run).mpr) A pos cap)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

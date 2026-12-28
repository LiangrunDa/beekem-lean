module

public import Proofs.BeeKEM.Security.SelectLevelsPinnedTypes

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

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

open Registration

variable (pm : PolyBound m) (pq : PolyBound q)
variable (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (sparse : ActiveSparse S)

include room sparse in
theorem flex_late (all : FlexLate pm pq hh S) (T : FlexCase P bits m q) :
    WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  have close := (FinalTests.overdue_iff pm pq T.d).flex_active (hh := hh)
    pm pq room sparse T
  rw [← window_iff,← close.iff_small,window_iff]
  apply along
  intro s
  let u := overdueTest pm pq T.d
  have good := all s (selectFlex pq s u T) (flex_same pq s u T)
  simpa only [flex_rate] using good

theorem flex_precise (all : FlexThin pm pq hh S) (T : FlexCase P bits m q) (s : Schedule q) (a : Nat) :
    ∃ b, Precise s a (magnitude (flexEvent hh S T
      (FinalTests.event (thinTest pm pq (flexLaw hh S T) T.d b)))) := by
  obtain ⟨b,low⟩ := all T.d s a
  let u := thinTest pm pq (flexLaw hh S T) T.d b
  obtain ⟨only,rare⟩ := flex_thin pm pq s hh S T b
  obtain ⟨l,bound⟩ := low (selectFlex pq s u T) rfl only rare
  refine ⟨b,l,fun z hz ↦ ?_⟩
  simpa only [flex_rate] using bound z hz

include room sparse in
theorem raw_late (all : RawLate pm pq hh S) (A : RawCase P bits m q) :
    WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  have close := (FinalTests.overdue_iff pm pq A.d).raw_active (hh := hh)
    pm pq room sparse A
  rw [← window_iff,← close.iff_small,window_iff]
  apply along
  intro s
  let u := overdueTest pm pq A.d
  have good := all s (selectRaw pq s u A) (raw_same pq s u A)
  simpa only [raw_rate] using good

theorem raw_precise (all : RawThin pm pq hh S) (A : RawCase P bits m q) (s : Schedule q) (a : Nat) :
    ∃ b, Precise s a (magnitude (rawEvent hh S A
      (FinalTests.event (thinTest pm pq (rawLaw hh S A) A.d b)))) := by
  obtain ⟨b,low⟩ := all A.d s a
  let u := thinTest pm pq (rawLaw hh S A) A.d b
  obtain ⟨only,rare⟩ := raw_thin pm pq s hh S A b
  obtain ⟨l,bound⟩ := low (selectRaw pq s u A) rfl only rare
  refine ⟨b,l,fun z hz ↦ ?_⟩
  simpa only [raw_rate] using bound z hz

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

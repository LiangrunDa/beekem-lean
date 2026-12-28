module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSheetGap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded)
open Automatic (sheet ceiling)
open Separation (Indices Rows inside excess)
open Pinned.Ancestry (groups audit)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {S : Setup P bits} {hh : ∀ z, 0 < h z}

theorem high_zero {R : Suite} {l u N v k : Nat} {hl : 0 < l}
    [MeasurableSpace R.PK] [MeasurableSpace R.SK] [MeasurableSpace R.DK] [MeasurableSpace R.Coins]
    (K : Keys R) (e : R.SK ↪ Bits N) (f : Transform (Draw R u v l) N)
    (B : Derived.Tagged R N u v) (D : Sources R Unit) {i : Slot v} {b : Nat}
    (few : TracePlan.Supports hl K e f k B
      (fun t ↦ Screen.Accept k i.val t → FilterBook.price k i t ≤ b)) :
    diff (Groups.originalRate hl K e f k B D (fun _ ↦ FilterBook.Heavy b k i)) = 0 := by
  have le := Replay.diff_le_mass hl K e f k B D (FilterBook.Heavy b k i)
  rw [Replay.event_zero _ _ _ _ _ _ _ _ (fun bit ω hit ↦ hit.2.not_ge (few bit ω hit.1))] at le
  exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm le bot_le)) (abs_nonneg _))

theorem flex_ceiling (T : FlexCase P bits m q) (z k : Nat) :
    flexEvent hh S T (Separation.excess T.d (ceiling m q)) z k = 0 := by
  apply high_zero (hl := hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T.player 0 z) (S.S z) (i := (T.d z).2.2.1) (b := ceiling m q z) (k := k)
  intro bit ω hit
  have log := Timing.actual_derived (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    k ω (fun _ ↦ bit) (flexPlayer T.player 0 z (Derived.tags ω.1))
    (Derived.transform (S.enc z) (S.decode z))
  exact Automatic.ceiling_limit (m := m) (q := q) (z := z) log hit

theorem raw_ceiling (A : RawCase P bits m q) (z k : Nat) :
    rawEvent hh S A (Separation.excess A.d (ceiling m q)) z k = 0 := by
  apply high_zero (hl := hh z) (S.K z) (S.e z) Data.unchanged
    (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (i := (A.d z).2.2.1) (b := ceiling m q z) (k := k)
  intro bit ω hit
  have log := Timing.actual_derived (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    k ω (fun _ ↦ bit) (rawPlayer q A.player 0 z) Data.unchanged
  exact Automatic.ceiling_limit (m := m) (q := q) (z := z) log hit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

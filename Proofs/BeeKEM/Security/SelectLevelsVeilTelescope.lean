module

public import Proofs.BeeKEM.Security.SelectLevelsVeilEnd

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

open Finset

abbrev Curve (m : Nat → Nat) := ∀ z, Nat → Veil.Plan (User (m z)) → ℝ

variable (F : Curve m)

noncomputable def atRow (z k d i : Nat) := F z k (Veil.row _ k d i)

noncomputable def step (z k d i : Nat) := atRow F z k d (i+1) - atRow F z k d i

theorem telescope (z k n : Nat) :
    ∑ d ∈ range n, ∑ i ∈ range k, step F z k d i =
      atRow F z k n 0 - atRow F z k 0 0 := by
  have eq (d : Nat) :
      ∑ i ∈ range k, step F z k d i = atRow F z k (d+1) 0 - atRow F z k d 0 := by
    rw [show ∑ i ∈ range k, step F z k d i = atRow F z k d k - atRow F z k d 0 from
      sum_range_sub (atRow F z k d) k]
    simp only [atRow,Veil.shift]
  simp_rw [eq]
  exact sum_range_sub (fun d ↦ atRow F z k d 0) n

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (z k : Nat)

theorem flex_begin (T : FlexCase P bits m q) :
    atRow (flexGap hh S T) z k 0 0 = flexGap hh S T z k (Veil.quiet _) := by
  simp only [atRow,flexGap,Veil.start]

theorem flex_finish (T : FlexCase P bits m q) :
    atRow (flexGap hh S T) z k (q z+1) 0 = totalFlex hh S T.player z k := by
  unfold totalFlex
  rw [one_tape,Residual.flexTotal,atRow,flexGap]
  exact congrArg diff (Veil.flex_finish _ _ _ _ _ _ _ _ (Actor.tagged_limit (fix T.player 0) z))

theorem flex_exact (T : FlexCase P bits m q) :
    totalFlex hh S T.player z k - flexGap hh S T z k (Veil.quiet _) =
      ∑ d ∈ range (q z+1), ∑ i ∈ range k, step (flexGap hh S T) z k d i := by
  rw [telescope,flex_finish,flex_begin]

theorem flex_cap (T : FlexCase P bits m q) :
    totalFlex hh S T.player z k = totalFlex hh S T.player z (clipped q z k) := by
  unfold totalFlex
  rw [one_tape,one_tape,Residual.flexTotal,flex_clip hh S T.player z k]
  rfl

theorem raw_begin (A : RawCase P bits m q) :
    atRow (rawGap hh S A) z k 0 0 = rawGap hh S A z k (Veil.quiet _) := by
  simp only [atRow,rawGap,Veil.start]

theorem raw_finish (A : RawCase P bits m q) :
    atRow (rawGap hh S A) z k (q z+1) 0 = totalRaw m q h hh S A.player z k := by
  unfold totalRaw
  rw [one_tape,Residual.rawTotal,atRow,rawGap]
  exact congrArg diff (Veil.raw_finish _ _ _ _ _ _ (Actor.originals_limit q (fix A.player 0) z))

theorem raw_exact (A : RawCase P bits m q) :
    totalRaw m q h hh S A.player z k - rawGap hh S A z k (Veil.quiet _) =
      ∑ d ∈ range (q z+1), ∑ i ∈ range k, step (rawGap hh S A) z k d i := by
  rw [telescope,raw_finish,raw_begin]

theorem raw_cap (A : RawCase P bits m q) :
    totalRaw m q h hh S A.player z k = totalRaw m q h hh S A.player z (clipped q z k) := by
  unfold totalRaw
  rw [one_tape,one_tape,Residual.rawTotal,raw_clip hh S A.player z k]
  rfl

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

module

public import Proofs.BeeKEM.Security.SelectLevelsSummitSecure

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

namespace Adaptive

open Distinct (Rank)
open Lottery.Retry (mean)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {r : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits)

variable (p : Checks P bits m q σ)

theorem flex_capped (b : Bool) (T : Tagged P bits m q σ r) (z k : Nat) :
    total (flexSide hh S p b T) z k =
      total (flexSide hh S p b T) z (clipped q z k) := by
  apply Finset.sum_congr rfl
  intro a _
  let c : Rank q := Function.update (fun j ↦ (0 : Slot (q j))) z a
  have eq : c z = a := Function.update_self _ _ _
  have cap := Disclosure.flex_capped hh S (tagged c (Screening.tagged (choose p c) b T)) z k
  rw [flex_side,flex_side,eq] at cap
  exact cap

theorem flex_zero (T : Tagged P bits m q σ r)
    (yes : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ a, ∀ i : Fin (Phase.Private.count r z),
      Summit.OnScores (hh z) (S.K z) (S.e z) (S.S z) k (p z a) a
        (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ ((fix T i.val z) (Derived.tags x)).value)) :
    WindowSmall q (total (flexSide hh S p false T)) := by
  refine ⟨_,Negligible.zero,fun z k pos cap ↦ ?_⟩
  have eq : total (flexSide hh S p false T) z k = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    unfold flexSide
    refine Eq.trans ?_ (Lottery.Retry.mean_const (Phase.Private.positive r z) (0 : ℝ))
    apply congrArg mean
    funext i
    exact Summit.flex_zero (hh z) (S.K z) (S.e z) (S.S z) k (p z a) a
      (S.enc z) (S.decode z) (fix T i.val z) (yes z k pos cap a i)
  simp [eq]

theorem raw_capped (b : Bool) (A : Phase.Private.Original P bits m σ r) (z k : Nat) :
    total (rawSide hh S p b A) z k =
      total (rawSide hh S p b A) z (clipped q z k) := by
  apply Finset.sum_congr rfl
  intro a _
  let c : Rank q := Function.update (fun j ↦ (0 : Slot (q j))) z a
  have eq : c z = a := Function.update_self _ _ _
  have cap := Disclosure.raw_capped (q := q) hh S (original c (Screening.original (choose p c) b A)) z k
  rw [raw_side,raw_side,eq] at cap
  exact cap

theorem raw_zero (A : Phase.Private.Original P bits m σ r)
    (yes : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ a, ∀ i : Fin (Phase.Private.count r z),
      Summit.OnScores (hh z) (S.K z) (S.e z) (S.S z) k (p z a) a
        Data.unchanged (fun _ ↦ fix A i.val z)) :
    WindowSmall q (total (rawSide hh S p false A)) := by
  refine ⟨_,Negligible.zero,fun z k pos cap ↦ ?_⟩
  have eq : total (rawSide hh S p false A) z k = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    unfold rawSide
    refine Eq.trans ?_ (Lottery.Retry.mean_const (Phase.Private.positive r z) (0 : ℝ))
    apply congrArg mean
    funext i
    exact Summit.raw_zero (hh z) (S.K z) (S.e z) (S.S z) k (p z a) a
      (fix A i.val z) (yes z k pos cap a i)
  simp [eq]

end Adaptive

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

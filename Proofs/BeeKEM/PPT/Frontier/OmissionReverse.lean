module

public import Proofs.BeeKEM.PPT.Frontier.OmissionBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Omission

open Finset Classical
open Polar (delta)
open Influence (cost lines margin)
open Census (Board Voters Line)

theorem invert (C : Finset Nat → Prop) (R : Finset Nat) (f : Finset Nat → ℝ)
    (D : Finset Nat) (sub : D ⊆ R) :
    delta (fun V ↦ if C (R \ V) then f (R \ D) else 0) D = column C R f D := by
  have rev (B) (_h : B ∈ D.powerset) : D \ B ∈ D.powerset :=
    mem_powerset.mpr sdiff_subset
  have twice (B) (h : B ∈ D.powerset) : D \ (D \ B) = B := by
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)]
  unfold delta column
  refine sum_bij' (fun B _ ↦ D \ B) (fun B _ ↦ D \ B)
    (fun B _ ↦ mem_powerset.mpr sdiff_subset) rev twice twice ?_
  intro V h
  have eq : (R \ D) ∪ (D \ V) = R \ V := by
    have le := mem_powerset.mp h
    ext x
    simp only [mem_union,mem_sdiff]
    have := @le x
    have := @sub x
    tauto
  rw [card_sdiff_of_subset (mem_powerset.mp h),eq]

variable {U : Type} {P : Suite} {n r : Nat} [DecidableEq U]
    (B : Board U P n) (A : Voters U P n r) (fill : P.SK)
    (R : Finset Nat) (E : Transcript U → Prop) (C : Transcript U → Finset Nat → Prop)

theorem by_line (hit : ∀ t, E t → t.guess = true) (D : Finset Nat) (sub : D ⊆ R) :
    delta (fun V ↦ cost B A fill (fun V t ↦ E t ∧ C t (R \ V)) V (R \ D)) D =
      ∑ l ∈ (lines B A fill R).filter (fun l ↦ E (B.finish (none,∅) l)),
        column (C (B.finish (none,∅) l)) R (margin B A fill l) D := by
  simp_rw [← invert _ _ _ D sub]
  unfold delta
  rw [sum_comm (s := filter _ _)]
  refine sum_congr rfl fun V _ ↦ ?_
  dsimp only
  rw [Influence.cost_sum B A fill R (fun V t ↦ E t ∧ C t (R \ V)) (fun _ _ ok ↦ hit _ ok.1) V (R \ D) sdiff_subset,
    ← mul_sum]
  simp only [sum_filter]
  refine congrArg (fun y : ℝ ↦ (-1 : ℝ) ^ (D.card - V.card) * y) (sum_congr rfl ?_)
  intro l _
  by_cases ok : E (B.finish (none,∅) l) <;> simp [ok]

end Omission

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsCenter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed encode)
open LeafChoice (blocked)
open TracePlan (required)
open Names (mandatory mask)
open Intervals (bias bill sample mix)
open RowBox (roof)
open Density (Dense)
open Levels.Retention (want level Good)

variable {i j : Slot q} {hh : 0 < h} {k B L r : Nat} {t : Transcript (User m)}
    {A : Finset (User m)} {w : Intervals.Weight} {c : Seed m q h}
    {α : Type} [Fintype α]

variable {I : Type} [Fintype I]

theorem many [Nonempty α] {F : I → α → Seed m q h} {J : Finset I}
    (yes : Dense (mix F) B k r i t)
    (included : ∀ j, Dense (F j) (2*B) k r i t → j ∈ J) :
    Fintype.card I ≤ 2*B*J.card := by
  classical
  let D := Density.index (Evidence.byLog q h k t) i (touched i t.log) r
  let f := fun j ↦ (Density.accepted (F j) D).card
  let N := Fintype.card α
  unfold Density.Dense at yes
  rw [Intervals.mix_count,Fintype.card_prod] at yes
  change Fintype.card I * N ≤ B * ∑ j, f j at yes
  have step (j : I) : 2*B*f j ≤ N + if j ∈ J then 2*B*N else 0 := by
    split
    · exact (Nat.mul_le_mul_left _ (card_le_univ _)).trans (Nat.le_add_left ..)
    next no =>
      have small : 2*B*f j < N := lt_of_not_ge (fun le ↦ no (included j le))
      exact small.le.trans (Nat.le_add_right ..)
  have sum := sum_le_sum (s := univ) fun j _ ↦ step j
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul] at sum
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N from Fintype.card_pos)
  rw [mul_comm (2*B),mul_assoc]
  rw [mul_assoc 2 B] at sum
  omega

open Strata (flat)

def withMask (h : Nat) (A : Finset (User m)) (q : Nat) :=
  fun u ↦ splice A (Intervals.prior (flat m q (h := h)) u)

theorem mask_dense (hh : 0 < h) (ok : fitsAt q h k B i t A) :
    Dense (withMask h A q) (Intervals.premium m q (h+1) B) k 0 i t := by
  obtain ⟨M,good,eq,cheap⟩ := ok
  apply prior hh good _ cheap
  rw [InRange,← eq]
  exact ⟨fun _ ↦ id,good.1.1⟩

theorem mask_fits (run : Replay.RealLog q hh k t)
    (yes : Dense (withMask h A q) B k 0 i t) :
    fitsAt q h k (B^32) i t A := by
  let : ∀ j : Intervals.Options m q, Nonempty ((bias j.val).Space m q h) :=
    Intervals.random_live m q h
  let F := fun l : Fin (h+1) ↦ fun j : Intervals.Options m q ↦
    fun u ↦ splice A (Intervals.random (flat m q l) j u)
  obtain ⟨l,hit⟩ := Intervals.of_mix
    (f := fun l ↦ mix (Intervals.component (F l))) yes
  obtain ⟨j,big⟩ := Intervals.of_mix hit
  exact sample_fits (w := bias j.val) (c := flat m q l) run rfl
    ((Intervals.component_iff (f := F l) (j := j)).mp big) l rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows

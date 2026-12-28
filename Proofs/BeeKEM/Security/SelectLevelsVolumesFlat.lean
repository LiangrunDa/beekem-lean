module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesTail

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (Good)
open TracePlan (required)
open Density (Dense Serves)
open Histograms (Group Shape shape act symmetric orbit representative)
open Cover (touched)

variable {t : Transcript (User m)} {i j : Slot q} {hh : 0 < h}
    {a b r k B R L W : Nat} {c : Seed m q h}

theorem plus_one {X : Type} (f : X → Nat) (S : Finset X) :
    (∑ x ∈ S, f x) + 1 ≤ ∏ x ∈ S, (f x+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s no ih =>
    rw [sum_insert no,prod_insert no]
    exact le_trans (by nlinarith [Nat.zero_le (f a * ∑ x ∈ s, f x)] : _ ≤ (f a+1)*((∑ x ∈ s, f x)+1))
      (Nat.mul_le_mul_left _ ih)

theorem total (c : Seed m q h) : ∑ x, Histograms.bins c.2 x = q+1 := by
  simp only [Histograms.bins,Fintype.card_subtype,sum_card_fiberwise_eq_card_filter,
    mem_univ,filter_true,card_univ,Slot,Fintype.card_fin]

theorem least (c : Seed m q h) : q+2 ≤ volume c := by
  have low := plus_one (Histograms.bins c.2) univ
  rw [total] at low
  exact low

theorem flat_of_le (small : volume c ≤ q+2) : ∀ j, c.2 j = c.2 0 := by
  intro j
  by_contra ne
  let y := c.2 0
  let f := Histograms.bins c.2
  let S := univ.erase y
  have fy : 0 < f y := Fintype.card_pos_iff.mpr ⟨⟨0,rfl⟩⟩
  have fj : 0 < f (c.2 j) := Fintype.card_pos_iff.mpr ⟨⟨j,rfl⟩⟩
  have pos : 0 < ∑ x ∈ S, f x :=
    fj.trans_le (single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (show c.2 j ∈ S from mem_erase.mpr ⟨ne,mem_univ _⟩))
  have tot : f y + ∑ x ∈ S, f x = q+1 :=
    (add_sum_erase _ _ (mem_univ y)).trans (total c)
  have vol : (f y+1)*∏ x ∈ S, (f x+1) = volume c :=
    mul_prod_erase _ (fun x ↦ f x + 1) (mem_univ y)
  have low := (Nat.mul_le_mul_left (f y+1) (plus_one f S)).trans (vol.le.trans small)
  nlinarith

theorem least_iff : volume c = q+2 ↔ ∃ d, ∀ j, c.2 j = d := by
  constructor
  · intro eq
    exact ⟨_,flat_of_le eq.le⟩
  rintro ⟨d,eq⟩
  apply le_antisymm _ (least _)
  rw [show c = (c.1,fun _ ↦ d) from Prod.ext rfl (funext eq)]
  exact flat_le ..

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes

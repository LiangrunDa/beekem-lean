module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesCount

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

def volume (c : Seed m q h) := units (shape c).2

theorem volume_pos (c : Seed m q h) : 0 < volume c := by
  unfold volume units
  apply prod_pos
  exact fun _ _ ↦ Nat.succ_pos _

theorem volume_act (g : Histograms.Group m q) (c : Seed m q h) :
    volume (act g c) = volume c := by
  unfold volume
  rw [← Histograms.shape_iff.mpr (show ∃ u, act u c = act g c from ⟨g,rfl⟩)]

theorem volume_eq (c : Seed m q h) (S : Finset (Fin (h+1)))
    (use : ∀ j, c.2 j ∈ S) :
    volume c = ∏ x ∈ S, (((shape c).2 x).val+1) := by
  apply (prod_subset (subset_univ S) ?_).symm
  intro x _ outside
  have no : IsEmpty {j // c.2 j = x} :=
    ⟨fun j ↦ outside (j.property ▸ use j.val)⟩
  change Fintype.card {j // c.2 j = x} + 1 = 1
  rw [Fintype.card_eq_zero]

theorem volume_le (c : Seed m q h) (S : Finset (Fin (h+1)))
    (use : ∀ j, c.2 j ∈ S) : volume c ≤ (q+2)^S.card := by
  rw [volume_eq c S use,← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun x _ ↦ ((shape c).2 x).isLt

theorem few_heights (low : (univ.image c.2).card ≤ r) : volume c ≤ (q+2)^r :=
  (volume_le c (univ.image c.2) (fun j ↦ mem_image_of_mem _ (mem_univ j))).trans
    (Nat.pow_le_pow_right (by omega) low)

theorem flat_le (x : User m → Bool) (d : Fin (h+1)) :
    volume (m := m) (q := q) (x,fun _ ↦ d) ≤ q+2 := by
  simpa only [card_singleton,pow_one] using
    volume_le (m := m) (q := q) (x,fun _ ↦ d) {d} (fun _ ↦ mem_singleton_self _)

theorem default_le (m q h : Nat) : volume (default : Seed m q h) ≤ q+2 :=
  flat_le (fun _ ↦ false) 0

theorem rep_le (s : Shape m q h) : volume (representative s) ≤ max (q+2) (units s.2) := by
  classical
  unfold representative
  split
  · rename_i yes
    unfold volume
    rw [yes.choose_spec]
    exact le_max_right _ _
  exact (default_le ..).trans (le_max_left _ _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes

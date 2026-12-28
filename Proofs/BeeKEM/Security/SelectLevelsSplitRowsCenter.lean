module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsFee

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

open Strata (flat)
open Intervals (component)
open Intervals.Quantile (center)

def fitsAt (q h k B : Nat) (i : Slot q) (t : Transcript (User m)) (A : Finset (User m)) :=
  let E := Evidence.byLog q h k t
  ∃ M, Good E i M ∧ M.initial = mask A ∧ charge E M (positions i t) ≤ B

theorem positions_sub (i : Slot q) (t : Transcript (User m)) :
    positions i t ⊆ touched i t.log :=
  map_inr_subset_iff_subset_toRight.mpr (Subset.refl _)

theorem center_initial {X : Type} {D : Finset X} {F : X → Profile m q}
    (pos : 0 < D.card) (same : ∀ u, (F u).initial = mask A) :
    (center h D F).initial = mask A := by
  funext b
  apply Bool.eq_iff_iff.mpr
  change (center h D F).mark (Sum.inl b : Address m q h) = true ↔ _
  rw [Intervals.Quantile.mark_iff]
  constructor
  · intro many
    obtain ⟨u,_,on⟩ := many.some pos
    rw [← same u]
    exact on
  intro yes
  apply Intervals.Quantile.all_many
  intro u _
  rw [← same u] at yes
  exact yes

theorem sample_fits (run : Replay.RealLog q hh k t) (base : w.base = 1)
    (yes : Dense (fun u ↦ splice A (sample (w.seed c) u)) B k 0 i t)
    (l : Fin (h+1)) (eq : c = flat m q l) :
    fitsAt q h k (B^32) i t A := by
  let : Nonempty (Fin (w.size h)) := ⟨⟨0,w.size_pos h⟩⟩
  let p := fun v ↦ splice A (w.seed c v)
  let D := Density.accepted (sample p)
    (Density.index (Evidence.byLog q h k t) i (touched i t.log) 0)
  let F := fun u ↦ encode i (sample p u)
  have size : Fintype.card (w.Space m q h) ≤ B * D.card := yes
  have good (u) (hu : u ∈ D) : Good (Evidence.byLog q h k t) i (F u) :=
    Intervals.Quantile.valid_seed run (Density.accept_iff.mp (Density.mem_accepted.mp hu))
  have align : ∀ a ∈ positions i t, ∀ u ∈ D, level (F u) a =
      want (sample (w.seed c) u) a := by
    intro a ha u _
    unfold F
    rw [Intervals.Quantile.match_own _ (positions_sub i t ha)]
    obtain ⟨j,_,rfl⟩ := mem_map.mp ha
    rfl
  obtain ⟨ok,fits,cheap⟩ := Intervals.Quantile.estimate hh base size
    (Intervals.Quantile.separate i p) good align
  refine ⟨_,ok,center_initial (Intervals.Average.positive size) (fun _ ↦ rfl),?_⟩
  exact (Intervals.flat_iff ok.2.2).mp ⟨l,eq ▸ fits.1,eq ▸ cheap⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows

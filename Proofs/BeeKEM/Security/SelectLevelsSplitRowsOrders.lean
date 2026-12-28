module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsMany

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

noncomputable def qualified (q h k B : Nat) (i : Slot q) (t : Transcript (User m)) :
    Finset (Separator.Order m) := by
  classical
  exact univ.filter fun p : Separator.Order m ↦
    ∃ a : Fin (m+2), fitsAt q h k B i t (Separator.first p a.val)

theorem mem_qualified {p : Separator.Order m} :
    p ∈ qualified q h k B i t ↔
      ∃ a : Fin (m+2), fitsAt q h k B i t (Separator.first p a.val) := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

def enough (q h k L B : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Fintype.card (Separator.Order m) ≤ L * (qualified q h k B i t).card

theorem enough_dense (hh : 0 < h) (yes : enough q h k L B i t) :
    Dense (masks m q h) (rate m q h L B) k 0 i t := by
  let F := fun p : Separator.Order m ↦
    mix fun a : Fin (m+2) ↦ cuts p a (Intervals.prior (flat m q (h := h)))
  refine mix_part (F := F) (B := (m+2)*Intervals.premium m q (h+1) B) (qualified q h k B i t) yes ?_
  intro p mem
  obtain ⟨a,ok⟩ := mem_qualified.mp mem
  have all := Intervals.mix_dense
    (f := fun b : Fin (m+2) ↦ cuts p b (Intervals.prior (flat m q (h := h)))) (y := a)
    (mask_dense hh ok)
  rw [Fintype.card_fin] at all
  exact all

theorem dense_enough (run : Replay.RealLog q hh k t) (yes : Dense (masks m q h) B k 0 i t) :
    enough q h k (2*B) ((2*B)^32) i t := by
  let : ∀ j : Intervals.Options m q, Nonempty ((bias j.val).Space m q h) :=
    Intervals.random_live m q h
  let F := fun p : Separator.Order m ↦
    mix fun a : Fin (m+2) ↦ cuts p a (Intervals.prior (flat m q (h := h)))
  unfold enough
  apply many (F := F) yes
  intro p hit
  obtain ⟨a,ok⟩ := Intervals.of_mix hit
  exact mem_qualified.mpr ⟨a,mask_fits run ok⟩

theorem subset (good : Good (Evidence.byLog q h k t) i (required hh i t)) :
    qualified q h k B i t ⊆
      Separator.orders (mandatory hh i t ∪ blocked k t) (mandatory hh i t) := by
  intro p mem
  obtain ⟨a,M,ok,eq,_⟩ := mem_qualified.mp mem
  have fits := Names.forced (hh := hh) ok.1 ok.2.1.ge
  rw [eq,Names.covers_iff] at fits
  exact Separator.mem_orders.mpr ⟨a,(Separator.of_inter (separated good)).mpr fits⟩

theorem separation_le (good : Good (Evidence.byLog q h k t) i (required hh i t))
    (yes : enough q h k L B i t) : separation hh k i t ≤ L := by
  have eq := Separator.count
    (show mandatory hh i t ⊆ mandatory hh i t ∪ blocked k t from subset_union_left)
  rw [card_union_of_disjoint (separated good)] at eq
  have pos : 0 < (qualified q h k B i t).card :=
    Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le yes)
  apply Nat.le_of_mul_le_mul_right _ pos
  exact (Nat.mul_le_mul_left _ (card_le_card (subset good))).trans (eq.le.trans yes)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows

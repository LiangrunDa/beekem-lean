module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsSplice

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

open Separator (orders)

variable {I : Type} [Fintype I]

theorem mix_part {F : I → α → Seed m q h} (J : Finset I) (size : Fintype.card I ≤ L*J.card)
    (yes : ∀ a ∈ J, Dense (F a) B k r i t) :
    Dense (mix F) (L*B) k r i t := by
  let D := Density.index (Evidence.byLog q h k t) i (touched i t.log) r
  let f := fun a ↦ (Density.accepted (F a) D).card
  have lower : J.card * Fintype.card α ≤ B * ∑ a ∈ J, f a := by
    rw [mul_sum]
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := J) (f := fun _ ↦ Fintype.card α) (g := fun a ↦ B * f a)
        fun a mem ↦ yes a mem)
  unfold Density.Dense
  rw [Intervals.mix_count,Fintype.card_prod,mul_assoc]
  refine (Nat.mul_le_mul_right _ size).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (lower.trans (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset (subset_univ J))))

def cuts (p : Separator.Order m) (a : Fin (m+2)) (F : α → Seed m q h) :=
  fun u ↦ splice (Separator.first p a.val) (F u)

def draw (F : α → Seed m q h) :=
  mix fun p : Separator.Order m ↦ mix fun a : Fin (m+2) ↦ cuts p a F

def separation (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Separator.fee (mandatory hh i t) (blocked k t)

theorem separated (good : Good (Evidence.byLog q h k t) i (required hh i t)) :
    Disjoint (mandatory hh i t) (blocked k t) := by
  apply disjoint_left.mpr
  intro b mem
  exact (Names.permits_iff (q := q)).mp (good.1.1 b (Names.mem_mandatory.mp mem))

theorem draw_dense {F : α → Seed m q h}
    (good : Good (Evidence.byLog q h k t) i (required hh i t))
    (yes : ∀ A, Names.Covers hh k i t (mask A) → Dense (fun u ↦ splice A (F u)) B k 0 i t) :
    Dense (draw F) (separation hh k i t * ((m+2)*B)) k 0 i t := by
  let A := mandatory hh i t
  let V := blocked k t
  have free : Disjoint A V := separated good
  have eq := Separator.count (show A ⊆ A ∪ V from subset_union_left)
  rw [card_union_of_disjoint free] at eq
  refine mix_part (orders (A ∪ V) A) eq.ge ?_
  intro p mem
  obtain ⟨a,ha⟩ := Separator.mem_orders.mp mem
  have fits := Names.covers_iff (hh := hh) (i := i) (t := t) (k := k) |>.mpr
    ((Separator.of_inter free).mp ha)
  simpa only [Fintype.card_fin] using Intervals.mix_dense
    (f := fun b : Fin (m+2) ↦ cuts p b F) (y := a) (yes _ fits)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows

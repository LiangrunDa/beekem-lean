module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileBoth

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {B : Nat} {w : Weight}

namespace Quantile

open scoped Classical

variable {X : Type} {D : Finset X} {F : X → Profile m q}
variable {p r : X → Prop} {y : Address m q h}

def Many (D : Finset X) (p : X → Prop) :=
  7 * D.card ≤ 8 * (D.filter p).card

theorem many_iff [DecidablePred p] : Many D p ↔ 7 * D.card ≤ 8 * (D.filter p).card := by
  unfold Many
  apply Iff.of_eq
  congr 6

theorem all_many (yes : ∀ x ∈ D, p x) : Many D p := by
  rw [Many,filter_true_of_mem yes]
  omega

theorem Many.mono (big : Many D p) (le : ∀ x ∈ D, p x → r x) : Many D r := by
  apply big.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨mem,yes⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem,le x mem yes⟩

theorem Many.some (big : Many D p) (pos : 0 < D.card) : ∃ x ∈ D, p x := by
  unfold Many at big
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (D.filter p).card by omega)
  exact ⟨x,mem_filter.mp hx⟩

theorem often_of_not_many [DecidablePred r] (no : ¬ Many D p)
    (le : ∀ x ∈ D, ¬ p x → r x) : D.card ≤ 8 * (D.filter r).card := by
  have sub : D ⊆ (D.filter p) ∪ (D.filter r) := by
    intro x hx
    by_cases yes : p x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,yes⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,le x hx yes⟩)
  have count := (card_le_card sub).trans (card_union_le ..)
  unfold Many at no
  omega

noncomputable def marks (h : Nat) (D : Finset X) (F : X → Profile m q) :=
  univ.filter fun y : Address m q h ↦ Many D fun x ↦ (F x).mark y = true

noncomputable def center (h : Nat) (D : Finset X) (F : X → Profile m q) :=
  TracePlan.pack (marks h D F)

theorem mem_marks : y ∈ marks h D F ↔ Many D fun x ↦ (F x).mark y = true :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem mark_iff : (center h D F).mark y = true ↔ Many D fun x ↦ (F x).mark y = true := by
  refine ⟨?_,fun big ↦ TracePlan.marked (mem_marks.mpr big)⟩
  rcases y with u|_|⟨j,l⟩
  · intro yes
    exact mem_marks.mp (of_decide_eq_true yes)
  · exact fun _ ↦ all_many fun _ _ ↦ rfl
  intro yes
  obtain ⟨v,mem,le⟩ := TracePlan.below.mp
    (of_decide_eq_true yes : l.val < (TracePlan.pack (marks h D F)).keep j)
  exact (mem_marks.mp mem).mono fun x _ prev ↦ decide_eq_true
    (le.trans_lt (of_decide_eq_true prev : v.val < (F x).keep j))

theorem cap (j : Slot q) : (center h D F).keep j ≤ h := TracePlan.cap _ _

end Quantile

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

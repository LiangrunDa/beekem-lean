module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileRadius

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

variable {I α : Type} [Fintype I] [Fintype α]
    {X : I → Type} [∀ j, Fintype (X j)]

theorem mix_count (f : I → α → Seed m q h) (D : Density.IndexSet m q h) :
    (Density.accepted (mix f) D).card = ∑ j, (Density.accepted (f j) D).card := by
  classical
  unfold Density.accepted
  rw [card_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [card_filter]
  refine sum_congr rfl fun u _ ↦ ?_
  unfold mix
  congr 2

theorem of_mix [Nonempty I] {f : I → α → Seed m q h}
    (yes : Dense (mix f) B k R i t) : ∃ j, Dense (f j) B k R i t := by
  by_contra! no
  let D := Density.index (Evidence.byLog q h k t) i (touched i t.log) R
  unfold Density.Dense at yes
  rw [mix_count,mul_sum,Fintype.card_prod] at yes
  have low : ∑ j, B * (Density.accepted (f j) D).card < ∑ _j : I, Fintype.card α :=
    sum_lt_sum_of_nonempty univ_nonempty fun j _ ↦ lt_of_not_ge (no j)
  rw [sum_const,card_univ,smul_eq_mul] at low
  exact low.not_ge yes

def component (f : ∀ j, X j → Seed m q h) (j : I) (u : ∀ j, X j) := f j (u j)

variable [DecidableEq I]

theorem component_count (f : ∀ j, X j → Seed m q h) (j : I) (D : Density.IndexSet m q h) :
    (Density.accepted (component f j) D).card =
      (Density.accepted (f j) D).card * Fintype.card (∀ l : {l // l ≠ j}, X l.val) := by
  rw [← card_univ,← card_product]
  apply card_equiv (Equiv.piSplitAt j X)
  intro u
  simp only [mem_product,mem_univ,and_true,Density.mem_accepted]
  rfl

theorem component_iff [∀ j, Nonempty (X j)] {f : ∀ j, X j → Seed m q h} {j : I} :
    Dense (component f j) B k R i t ↔ Dense (f j) B k R i t := by
  unfold Density.Dense
  rw [component_count,Fintype.card_congr (Equiv.piSplitAt j X),Fintype.card_prod,
    ← mul_assoc,Nat.mul_le_mul_right_iff Fintype.card_pos]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

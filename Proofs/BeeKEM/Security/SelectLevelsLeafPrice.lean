module

public import Proofs.BeeKEM.Security.SelectLevelsLeafCharges

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed)
open Replay.Nearby (different edits Near pending)
open TracePlan (required Contains)

variable {E : Evidence m q h} {M N : Profile m q} {i j : Slot q}
    {t : Transcript (User m)} {k R : Nat} {a : Coord m q} {b : User m}

def least (g : Bool → Nat) := min (g false) (g true)

theorem least_le (g : Bool → Nat) (x : Bool) : least g ≤ g x := by
  cases x
  · exact min_le_left ..
  exact min_le_right ..

theorem attained (g : Bool → Nat) : ∃ x, g x = least g := by
  rcases le_total (g false) (g true) with h|h
  · exact ⟨false,(min_eq_left h).symm⟩
  exact ⟨true,(min_eq_right h).symm⟩

def price (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  let E := Evidence.byLog q h k t
  let M := required hh i t
  least (fun x ↦ (initialCosts E M i t x).card) + least (fun y ↦ (rowCosts E M i t y).card)

theorem price_le (hh : 0 < h) (x y : Bool) :
    price hh k i t ≤
    (initialCosts (Evidence.byLog q h k t) (required hh i t) i t x).card +
    (rowCosts (Evidence.byLog q h k t) (required hh i t) i t y).card :=
  Nat.add_le_add (least_le _ x) (least_le _ y)

theorem four_iff (hh : 0 < h) :
    Near (references hh (choices m q)) k R i t ↔
    (Evidence.byLog q h k t).optimal.keep i = h ∧ price hh k i t ≤ R := by
  rw [near_iff hh]
  refine and_congr_right fun top ↦ ?_
  constructor
  · rintro ⟨a,low⟩
    rw [choices,split_cost hh top] at low
    exact (price_le hh _ _).trans low
  intro small
  let E := Evidence.byLog q h k t
  let M := required hh i t
  obtain ⟨x,hx⟩ := attained (fun x ↦ (initialCosts E M i t x).card)
  obtain ⟨y,hy⟩ := attained (fun y ↦ (rowCosts E M i t y).card)
  obtain ⟨a,eq⟩ := has_choice m q x y
  refine ⟨a,?_⟩
  rw [eq,split_cost hh top]
  exact (congrArg₂ Nat.add hx hy).le.trans small

def missed (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ (Profile.entire m q).OutsideWallet t.log k ∧
    ((Evidence.byLog q h k t).optimal.keep i ≠ h ∨ R < price hh k i t)

theorem pending_iff (hh : 0 < h) :
    pending (references hh (choices m q)) k R i t ↔ missed hh k R i t := by
  rw [pending,missed,four_iff hh,not_and_or,not_le]
  tauto

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice

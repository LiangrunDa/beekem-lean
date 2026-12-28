module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalBill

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

def budget (B : Nat) := 4*B^4

theorem budget_pos (pos : 0 < B) : 0 < budget B := by unfold budget; positivity

theorem choose_lower :
    (bias (choice c M N T)).lower M T ≤ bill c M N T :=
  (bias (choice c M N T)).lower_bound rfl

theorem choose_upper :
    (bias (choice c M N T)).upper c N T ≤ ((support M T).card+1 : Nat) := by
  rw [Weight.upper_iff,Nat.cast_add,Nat.cast_one]
  simp only [bias,Nat.cast_add,Nat.cast_one]
  exact (pivot_lt _ _).le

theorem choose_fits (le : Contains N M) (fits : bounds c M T) (cheap : bill c M N T ≤ B) :
    (bias (choice c M N T)).Fits c M N T (budget B) := by
  let w := bias (choice c M N T)
  have ok := w.fits_of_budgets rfl le fits (choose_lower.trans cheap) choose_upper
  refine ⟨fits,ok.2.trans (Nat.mul_le_mul_right _ ?_)⟩
  have low := support_power.trans cheap
  calc
    (B * 2^((support M T).card+1))^2
        ≤ (B * (B * 2))^2 := by
          rw [pow_succ 2 (support M T).card]
          exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ low)) _
    _ = budget B := by unfold budget; ring

def Affordable (c : Seed m q h) (B k R : Nat) (i : Slot q) (t : Transcript (User m)) :=
  let E := Evidence.byLog q h k t
  ∃ M T, Good E i M ∧ (touched i t.log \ T).card ≤ R ∧
    bounds c M T ∧ bill c M (roof E M) T ≤ B

theorem affordable_of_bias (base : w.base = 1) (yes : w.Admits c B k R i t) :
    Affordable c (B^2) k R i t := by
  obtain ⟨M,T,good,small,fits⟩ := yes
  exact ⟨M,T,good,small,fits.1,bill_le base (RowBox.lower_le good) fits⟩

theorem bias_of_affordable (yes : Affordable c B k R i t) :
    ∃ y : Fin (Fintype.card (Coord m q)+1), (bias y.val).Admits c (budget B) k R i t := by
  obtain ⟨M,T,good,small,fits,cheap⟩ := yes
  exact ⟨⟨_,Nat.lt_succ_of_le choice_le⟩,M,T,good,small,
    choose_fits (RowBox.lower_le good) fits cheap⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

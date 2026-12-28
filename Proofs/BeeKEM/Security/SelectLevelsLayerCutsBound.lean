module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsDual

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (level want Good)
open RowBox (roof)
open Cover (touched)
open TracePlan (required)
open Names (mandatory)
open LeafChoice (blocked)

variable {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}
    {k L B R : Nat} {E : Evidence m q h} {M N : Profile m q}
    {T : Finset (Slot q)} {f : Slot q → Nat} {v : Stack q h} {d : Fin h}
    {A : Finset (User m)}

theorem base_inside (good : Good E i M) : inside M (roof E M) T M.keep :=
  fun j _ ↦ ⟨le_rfl,(RowBox.lower_le good).2 j⟩

theorem cost_dual (hh : 0 < h) (good : Good E i M) :
    cost E T M M.keep ≤ dual E T M * (q+1)^(high T M).card := by
  rw [cost,dual,price,mul_assoc,← mul_prod_erase _ _ (mem_univ (⟨0,hh⟩ : Fin h)),
    first_upper hh]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul (fee_mono (first_lower hh) (Subset.refl _))
  rw [← high_sum hh good.2.2,← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro d _
  exact (SplitRows.separate_pow (disjoint (T := T) (base_inside good) d)).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (min_le_left ..))

theorem dual_fit (hh : 0 < h) (good : Good (Evidence.byLog q h k t) i M)
    (fee : dual (Evidence.byLog q h k t) (rows i t) M ≤ L)
    (few : (high (rows i t) M).card ≤ R) :
    fits h k (L*(q+1)^R) i t :=
  ⟨_,_,good,base_inside good,(cost_dual hh good).trans
    (Nat.mul_le_mul fee (Nat.pow_le_pow_right (Nat.succ_pos _) few))⟩

def smaller (E : Evidence m q h) (T : Finset (Slot q)) (M : Profile m q) :=
  min (must M).card (avoid E).card +
    min (active T M).card (refused T E).card + (high T M).card

theorem cost_count (hh : 0 < h) (good : Good E i M) :
    cost E T M M.keep ≤ (m+q+2)^(smaller E T M) := by
  refine (cost_dual hh good).trans ?_
  rw [dual,smaller,pow_add,pow_add]
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul
    · exact (SplitRows.separate_pow (apart good)).trans (Nat.pow_le_pow_left (by omega) _)
    exact (SplitRows.separate_pow (active_free good)).trans (Nat.pow_le_pow_left (by omega) _)
  exact Nat.pow_le_pow_left (by omega) _

theorem counted (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (clean : ¬ Turns.conflict hh k i t)
    (low : smaller (Evidence.byLog q h k t) (rows i t) (required hh i t) ≤ R) :
    fits h k ((m+q+2)^R) i t := by
  have old := (Turns.checked_disjoint run.log hit).mpr (not_not.mp (Turns.conflict_iff.not.mp clean))
  have good := Retention.mandatory hh ((run.checked hit).mpr old)
  exact ⟨_,_,good,base_inside good,(cost_count hh good).trans (Nat.pow_le_pow_right (by omega) low)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

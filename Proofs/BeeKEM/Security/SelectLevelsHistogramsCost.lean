module

public import Proofs.BeeKEM.Security.SelectLevelsHistogramsPool

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (Good)
open TracePlan (required)
open Density (Dense)
open LayerCuts (sampleSet)

variable {t : Transcript (User m)} {i j : Slot q} {hh : 0 < h}
    {d r k B : Nat} {c : Seed m q h}

variable {L e : Nat}

theorem choice.mono (ok : choice h d L k i t) (le : e ≤ d) : choice h e L k i t := by
  obtain ⟨α,inst,ne,F,sym,hit⟩ := ok
  exact ⟨α,inst,ne,F,symAt_of_le sym le,hit⟩

theorem choice_of_pool (d : Nat) (hit : Dense (pool m q h) B k 0 i t) :
    choice h d B k i t :=
  ⟨Space m q h,inferInstance,inferInstance,_,(pool_symmetric m q h).symAt_of d,hit⟩

theorem choice_top : choice h h B k i t ↔ ∃ c : Seed m q h, Dense (orbit c) B k 0 i t := by
  simp only [choice,symAt_self,orbit_iff]

theorem choice_one :
    choice h 1 B k i t ↔ ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (F : α → Seed m q h),
      LayerCuts.invariant F ∧ Dense F B k 0 i t := by
  simp only [choice,symAt_one]

theorem fits_of_bill (ok : choice h d L k i t) (pay : bill hh d i t * L ≤ B) :
    fits hh k B i t := by
  rcases le_total d h with low|low
  · exact ⟨d,low,L,ok,pay⟩
  refine ⟨h,le_rfl,L,ok.mono low,le_trans (Nat.mul_le_mul_right _ ?_) pay⟩
  unfold bill price
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
    (Nat.succ_le_succ low))) (Nat.pow_le_pow_right (by positivity)
      ((below_top hh i t).trans (Nat.zero_le _)))

theorem fits_of_bound (ok : choice h d L k i t) (few : (Strata.above hh i t d).card ≤ r)
    (pay : price m q h d r * L ≤ B) : fits hh k B i t :=
  fits_of_bill ok (le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) few))) pay)

theorem fits_top (hh : 0 < h) (hit : Dense (orbit c) L k 0 i t) :
    fits hh k ((m+2)^2 * (q+2)^(h+1) * L) i t := by
  apply fits_of_bound (choice_top.mpr ⟨c,hit⟩) (below_top hh i t)
  simp [price]

theorem fits_checked (run : Replay.RealLog q hh k t) (screen : Screen.Accept k i.val t)
    (ok : fits hh k B i t) : TracePlan.CheckedOld hh k i t :=
  checked run screen (dense run ok)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms

module

public import Proofs.BeeKEM.Security.PhaseLearningPruneTally

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Wide.Select.Lottery.Retry (mean_diff)

variable {α : Type*} [Fintype α] {u v w : Nat}

def yes (p : α → Bool) : Finset α := Finset.univ.filter fun x ↦ p x = true

noncomputable def portion (p : α → Bool) : ℝ := ((yes p).card : ℝ) / Fintype.card α

noncomputable def margin (p : Bool → α → Bool) : ℝ := diff fun b ↦ portion (p b)

theorem formula (p : Bool → α → Bool) :
    margin p = (((yes (p true)).card : ℝ) - (yes (p false)).card) / Fintype.card α := by
  rw [margin,diff,portion,portion,sub_div]

theorem portion_three (p : Fin u × Fin v × Fin w → Bool) :
    portion p = mean fun i ↦ mean fun j ↦ rate (fun l ↦ p (i,j,l)) := by
  simp only [portion,yes,mean,rate,hits,Finset.natCast_card_filter,
    Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← Finset.sum_div]
  rw [div_div,div_div]
  congr 1
  ring

theorem margin_three (p : Bool → Fin u × Fin v × Fin w → Bool) :
    margin p = mean fun i ↦ mean fun j ↦ diff (fun b ↦ rate (fun l ↦ p b (i,j,l))) := by
  simp only [margin,portion_three,mean_diff]

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally

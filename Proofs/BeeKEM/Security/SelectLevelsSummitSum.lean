module

public import Proofs.BeeKEM.Security.SelectLevelsSummitCommute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Adaptive

open Distinct (Rank)
open Lottery.Retry (mean)

open Finset

abbrev Rows (q : Nat → Nat) := ∀ z, Nat → Slot (q z) → ℝ

noncomputable def total (F : Rows q) : Amount := fun z k ↦ ∑ i, F z k i

def Each (F : Rows q) : Prop :=
  ∀ c : Rank q, UniformSmall (magnitude fun z k ↦ F z k (c z))

theorem Each.total_small {F : Rows q} (ok : Each F) (pq : PolyBound q) :
    UniformSmall (magnitude (total F)) := by
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  have largest (z : Nat) : ∃ i, ∀ j, |F z (w z) j| ≤ |F z (w z) i| := by
    obtain ⟨i,_,best⟩ := exists_max_image univ (fun j ↦ |F z (w z) j|) univ_nonempty
    exact ⟨i,fun j ↦ best j (mem_univ _)⟩
  choose c best using largest
  apply (((ok c).schedule w pos).mul_poly (pq.add (PolyBound.const 1))).mono
  intro z
  have bound : |total F z (w z)| ≤ ((q z+1 : Nat) : ℝ) * |F z (w z) (c z)| := by
    calc
      _ ≤ ∑ j, |F z (w z) j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Slot (q z), |F z (w z) (c z)| := sum_le_sum fun j _ ↦ best z j
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simpa only [magnitude,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal bound

theorem residual {x : Amount} {F good bad : Rows q}
    (sum : ∀ z k, x z k = total F z k)
    (split : ∀ z k i, F z k i = good z k i + bad z k i)
    (ok : Each good) (pq : PolyBound q) :
    UniformSmall (magnitude x) ↔ UniformSmall (magnitude (total bad)) := by
  apply Screening.small_iff _ (ok.total_small pq)
  intro z k
  simp only [sum,total,split,sum_add_distrib]

end Adaptive

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

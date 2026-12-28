module

public import Proofs.BeeKEM.Security.SelectLevelsVeilTelescope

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

open Finset

abbrev Index (s : Schedule q) := ∀ z, Slot (q z) × Fin (s.win z)

variable (F : Curve m) (s : Schedule q)

noncomputable def changeAt (j : Index s) (z : Nat) :=
  step F z (s.win z) (j z).1.val (j z).2.val

def Single (F : Curve m) (q : Nat → Nat) : Prop :=
  ∀ (s : Schedule q) (j : Index s), Negligible (fun z ↦ ENNReal.ofReal |changeAt F s j z|)

theorem best :
    ∃ j : Index s, ∀ z d i, d < q z+1 → i < s.win z →
      |step F z (s.win z) d i| ≤ |changeAt F s j z| := by
  have high (z : Nat) : ∃ a : Slot (q z) × Fin (s.win z), ∀ d i, d < q z+1 → i < s.win z →
      |step F z (s.win z) d i| ≤ |step F z (s.win z) a.1.val a.2.val| := by
    have : NeZero (s.win z) := ⟨Nat.ne_of_gt (s.pos z)⟩
    obtain ⟨a,_,h⟩ := exists_max_image univ
      (fun j : Slot (q z) × Fin (s.win z) ↦ |step F z (s.win z) j.1.val j.2.val|)
      univ_nonempty
    exact ⟨a,fun d i ld li ↦ h (⟨d,ld⟩,⟨i,li⟩) (mem_univ _)⟩
  choose j h using high
  exact ⟨j,h⟩

theorem largest :
    ∃ j : Index s, ∀ z,
      |atRow F z (s.win z) (q z+1) 0 - atRow F z (s.win z) 0 0| ≤
        ((q z+1 : Nat) : ℝ) * ((s.win z : ℝ) * |changeAt F s j z|) := by
  obtain ⟨j,bound⟩ := best F s
  refine ⟨j,fun z ↦ ?_⟩
  rw [← telescope]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ range (q z+1), ∑ _i ∈ range (s.win z), |changeAt F s j z| := by
      refine sum_le_sum fun d hd ↦ (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun i hi ↦ bound z d i (mem_range.mp hd) (mem_range.mp hi)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]

variable {s F}

theorem Single.close (pq : PolyBound q) (ok : Single F q) :
    WindowSmall q (fun z k ↦ atRow F z k (q z+1) 0 - atRow F z k 0 0) := by
  apply Pinned.along
  intro s
  obtain ⟨j,le⟩ := largest F s
  have pw : PolyBound s.win := by
    obtain ⟨a,b,h⟩ := pq.add (PolyBound.const 2)
    exact ⟨a,b,fun z hz ↦ (s.cap z).trans (h z hz)⟩
  apply (((ok s j).mul_poly pw).mul_poly (pq.add (PolyBound.const 1))).mono
  intro z
  simpa only [magnitude,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal (le z)

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

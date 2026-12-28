module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyCurve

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

namespace Distinct

open Finset
abbrev Rank (q : Nat → Nat) := ∀ z, Slot (q z)

variable (F : Values) (q : Nat → Nat)

noncomputable def variation : Amount :=
  fun z k ↦ ∑ b ∈ range (q z+1), |step F z k b|

def Single : Prop :=
  ∀ (s : Schedule q) (j : Rank q),
    Negligible (fun z ↦ ENNReal.ofReal |step F z (s.win z) (j z).val|)

theorem dominated (z k : Nat) (j : Slot (q z)) :
    |step F z k j.val| ≤ variation F q z k :=
  single_le_sum (f := fun b ↦ |step F z k b|) (fun _ _ ↦ abs_nonneg _) (mem_range.mpr j.isLt)

theorem largest (s : Schedule q) :
    ∃ j : Rank q, ∀ z, variation F q z (s.win z) ≤
      ((q z+1 : Nat) : ℝ) * |step F z (s.win z) (j z).val| := by
  have high (z : Nat) : ∃ a : Slot (q z), ∀ b, b < q z+1 →
      |step F z (s.win z) b| ≤ |step F z (s.win z) a.val| := by
    obtain ⟨a,_,h⟩ := exists_max_image univ
      (fun j : Slot (q z) ↦ |step F z (s.win z) j.val|) univ_nonempty
    exact ⟨a,fun b hb ↦ h ⟨b,hb⟩ (mem_univ _)⟩
  choose j h using high
  refine ⟨j,fun z ↦ ?_⟩
  calc
    _ ≤ ∑ _b ∈ range (q z+1), |step F z (s.win z) (j z).val| :=
      sum_le_sum fun b hb ↦ h z b (mem_range.mp hb)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]

theorem total_le (z k : Nat) : |F z k (q z+1) - F z k 0| ≤ variation F q z k := by
  rw [← telescope]
  exact abs_sum_le_sum_abs _ _

variable {q F}

theorem variation_iff (pq : PolyBound q) :
    Single F q ↔ WindowSmall q (variation F q) := by
  constructor
  · intro ok
    apply Pinned.along
    intro s
    obtain ⟨j,le⟩ := largest F q s
    apply ((ok s j).mul_poly (pq.add (PolyBound.const 1))).mono
    intro z
    have pos := (abs_nonneg _).trans (total_le F q z (s.win z))
    simpa only [magnitude,abs_of_nonneg pos,ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (le z)
  rintro ⟨ε,small,lim⟩ s j
  exact small.mono fun z ↦ (ENNReal.ofReal_le_ofReal
    ((dominated F q z (s.win z) (j z)).trans (le_abs_self _))).trans
      (lim z _ (s.pos z) (s.cap z))

theorem Single.close (pq : PolyBound q) (ok : Single F q) :
    WindowSmall q (fun z k ↦ F z k (q z+1) - F z k 0) := by
  obtain ⟨ε,small,lim⟩ := (variation_iff pq).mp ok
  exact ⟨ε,small,fun z k lo hi ↦ (ENNReal.ofReal_le_ofReal
    ((total_le F q z k).trans (le_abs_self _))).trans (lim z k lo hi)⟩

end Distinct

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

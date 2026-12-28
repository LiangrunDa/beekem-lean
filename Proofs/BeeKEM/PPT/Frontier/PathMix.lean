module

public import Proofs.BeeKEM.PPT.Frontier.PoolFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Paths

noncomputable def avg {ι : Type} (s : Finset ι) (f : ι → ℝ) :=
  (∑ i ∈ s, f i) / (s.card : ℝ)

open Classical in
noncomputable def fiber {ι γ : Type} (s : Finset ι) (x : ι → γ) (c : γ) :=
  s.filter (fun i ↦ x i = c)

open Finset

variable {ι γ : Type}

private theorem avg_le {s : Finset ι} {f : ι → ℝ} {a : ℝ} (na : 0 ≤ a)
    (bound : ∀ i ∈ s, f i ≤ a) : avg s f ≤ a := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [avg] using na
  have pos : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  rw [avg, div_le_iff₀ pos, mul_comm]
  exact (sum_le_card_nsmul _ _ _ bound).trans_eq (nsmul_eq_mul _ _)

private theorem fiber_avg_mem {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) (x : ι → γ) (c : γ) :
    avg (fiber s x c) f ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have bounded (i) (hi : i ∈ fiber s x c) := hf i (mem_filter.mp hi).1
  exact ⟨div_nonneg (sum_nonneg fun i hi ↦ (bounded i hi).1) (Nat.cast_nonneg _),
    avg_le zero_le_one (fun i hi ↦ (bounded i hi).2)⟩

private theorem regroup (s : Finset ι) (x : ι → γ) (f : ι → ℝ) (h : γ → ℝ)
    (eq : ∀ c, (fiber s x c).Nonempty → h c = avg (fiber s x c) f) :
    avg s f = avg s (h ∘ x) := by
  classical
  have maps : ∀ i ∈ s, x i ∈ s.image x := fun _ ↦ mem_image_of_mem x
  simp only [avg, Function.comp_apply]
  rw [← sum_fiberwise_of_maps_to maps f, ← sum_fiberwise_of_maps_to' maps h]
  refine congrArg (fun r : ℝ ↦ r / s.card) (sum_congr rfl fun c hc ↦ ?_)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  have ne : (fiber s x (x i)).Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  rw [sum_const, nsmul_eq_mul, eq _ ne, avg]
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr ne).ne')).symm

theorem mix (s t : Finset ι) (x y : ι → γ) (f g : ι → ℝ) {ε δ : ℝ} (nd : 0 ≤ δ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ i ∈ t, g i ∈ Set.Icc (0 : ℝ) 1)
    (now : ∀ h : γ → ℝ, (∀ c, h c ∈ Set.Icc (0 : ℝ) 1) →
      |avg s (h ∘ x) - avg t (h ∘ y)| ≤ ε)
    (next : ∀ c, (fiber s x c).Nonempty → (fiber t y c).Nonempty →
      |avg (fiber s x c) f - avg (fiber t y c) g| ≤ δ) :
    |avg s f - avg t g| ≤ ε + δ := by
  classical
  let left := fun c ↦ avg (fiber s x c) f
  let h := fun c ↦ if (fiber t y c).Nonempty then avg (fiber t y c) g else left c
  have range (c : γ) : h c ∈ Set.Icc (0 : ℝ) 1 := by
    unfold h
    split
    · exact fiber_avg_mem hg y c
    · exact fiber_avg_mem hf x c
  have local_bound (i) (hi : i ∈ s) : |(left ∘ x) i - (h ∘ x) i| ≤ δ := by
    by_cases ne : (fiber t y (x i)).Nonempty
    · simp only [Function.comp_apply,h,ite_eq_left ne]
      exact next (x i) ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩ ne
    · simpa only [Function.comp_apply,h,ite_eq_right ne,sub_self,abs_zero] using nd
  rw [regroup s x f left (fun _ _ ↦ rfl),regroup t y g h (fun _ ne ↦ ite_eq_left ne),
    add_comm ε δ]
  refine (abs_sub_le _ (avg s (h ∘ x)) _).trans (add_le_add ?_ (now h range))
  rw [avg,avg,← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]
  exact (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans
    (avg_le nd local_bound)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Paths

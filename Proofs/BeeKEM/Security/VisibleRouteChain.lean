module

public import Proofs.BeeKEM.Security.Hybrid
public import Proofs.BeeKEM.Security.Negligible

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Prefix

theorem chain {f : Nat → Nat → ℝ} {L : Nat → Nat} (pl : PolyBound L)
    (pos : ∀ z, 0 < L z)
    (step : ∀ a : ∀ z, Fin (L z),
      Negligible fun z ↦ ENNReal.ofReal |f z ((a z).val+1) - f z (a z).val|) :
    Negligible fun z ↦ ENNReal.ofReal |f z (L z) - f z 0| := by
  have bound (z : Nat) : ∃ a : Fin (L z),
      |f z (L z) - f z 0| ≤ (L z : ℝ) * |f z (a.val+1) - f z a.val| := by
    obtain ⟨i,hi,largest⟩ := Finset.exists_max_image (Finset.range (L z))
      (fun j ↦ |f z (j+1) - f z j|) ⟨0,Finset.mem_range.mpr (pos z)⟩
    refine ⟨⟨i,Finset.mem_range.mp hi⟩,?_⟩
    rw [abs_sub_comm]
    apply Hybrid.telescope
    intro j hj
    rw [abs_sub_comm]
    exact largest j (Finset.mem_range.mpr hj)
  choose a ha using bound
  apply ((step a).mul_poly pl).mono
  intro z
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal (ha z)

theorem combine {x y : Nat → ℝ} (one : Negligible fun z ↦ ENNReal.ofReal |x z - y z|)
    (two : Negligible fun z ↦ ENNReal.ofReal |y z|) :
    Negligible fun z ↦ ENNReal.ofReal |x z| := by
  apply (one.add two).mono
  intro z
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [sub_zero] using abs_sub_le (x z) (y z) 0)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Prefix

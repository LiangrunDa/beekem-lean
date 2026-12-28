module

public import Proofs.BeeKEMVariants.Common.UniformChoice
public import Proofs.BeeKEMVariants.D1.Simulation.Bounds

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Uniform

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Bounds UniformChoice
open scoped ENNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ}

def scores (S : Setup P bits) (wire : PPT.Wire P) (N : ℕ → ℕ) (C : Code) : Scores P N :=
  fun z k i e b v ↦ C.accept ((z,k),(i.val,e.val),b)
    (PPT.Wire.keyInput S wire PPT.Frontier.frame z v)

variable {S : Setup P bits} {wire : PPT.Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem conclude_hkr {Δ : ℕ → ℕ → ℝ}
    (p : PPT.Frontier.Inputs S wire m q r) (secure : PPT.Frontier.HKR S wire) (extra : ℕ)
    (clip : ∀ z k, 1 ≤ k → Δ z k = Δ z (min k (K q z)))
    (build : ∀ d, ∃ (N L : ℕ → ℕ) (C : Code), Fast N ∧ PolyBound L ∧
      ∀ z k, 1 ≤ k → k ≤ K q z → ∀ η : ℝ, 0 ≤ η →
        (∀ i e b, |diff S (scores S wire N C) z k i e b| ≤ η) →
        |Δ z k| ≤ retryError q m extra d z + (L z : ℝ) * η) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |Δ z k|) := by
  apply UniformSmall.by_approximation
  intro d
  obtain ⟨N,L,C,hN,hL,bound⟩ := build d
  have ok : Accepts S wire q N (scores S wire N C) C := fun _ _ _ _ _ _ _ _ ↦ rfl
  obtain ⟨ε,small,each⟩ := entry_small p secure hN ok
  let loss := fun z ↦ (L z : ℝ≥0∞) * ENNReal.ofReal (ε z)
  refine ⟨_,fun z _ ↦ loss z,retry_accuracy q m extra d,
    ⟨loss,small.mul_poly hL,fun _ _ _ ↦ le_rfl⟩,?_⟩
  intro z k hk
  have pos : 1 ≤ K q z := Nat.succ_pos _
  have lo := le_min hk pos
  have hi := min_le_right k (K q z)
  have step := bound z _ lo hi (max (ε z) 0) (le_max_right _ _)
    (fun i e b ↦ (each z _ lo hi i e b).trans (le_max_left _ _))
  rw [← clip z k hk] at step
  refine (ENNReal.ofReal_le_ofReal step).trans (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
  · apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_left (by unfold retryError; positivity) (by exact_mod_cast pos)
  · simp [loss, ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end BeeKEMVariants.Dynamic.D1Uniform

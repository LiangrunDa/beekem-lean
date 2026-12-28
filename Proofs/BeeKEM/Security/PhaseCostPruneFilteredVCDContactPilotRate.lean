module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDContactPilot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open Neighborhood (Coord)
open scoped ENNReal

variable {m q n : Nat} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → Trace m) (H : Coord m q → Bool) (k : Nat)

theorem tryout_scale [IsProbabilityMeasure μ] [Countable Ω] [MeasurableSingletonClass Ω]
    (n C : Nat) :
    tryout μ X q k n C ≤ ((n+1 : Nat) : ℝ) * audit μ X H k C := by
  refine (tryout_le μ X H k n C).trans ?_
  have nn : 0 ≤ attempts μ X H k C := measureReal_nonneg
  have pp : 0 ≤ pair μ X H k := measureReal_nonneg
  rw [audit,Nat.cast_add,Nat.cast_one]
  nlinarith [mul_nonneg nn (Nat.cast_nonneg (α := ℝ) n)]

theorem minimum (q C : Nat) :
    ∃ U : Coord m q → Bool, ∀ D : Coord m q → Bool, audit μ X U k C ≤ audit μ X D k C := by
  obtain ⟨U,_,ok⟩ := Finset.exists_min_image Finset.univ
    (fun D : Coord m q → Bool ↦ audit μ X D k C) Finset.univ_nonempty
  exact ⟨U,fun D ↦ ok D (Finset.mem_univ _)⟩

noncomputable def benchmark (q C : Nat) :=
  Classical.choose (minimum μ X k q C)

theorem sections {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [Countable β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (ν : Measure α) [IsProbabilityMeasure ν] (ρ : Measure β) [IsProbabilityMeasure ρ]
    (E : Set (α × β)) :
    Integrable (fun x ↦ ρ.real (Prod.mk x ⁻¹' E)) ν ∧
    (ν.prod ρ).real E = ∫ x, ρ.real (Prod.mk x ⁻¹' E) ∂ν := by
  have hE := (Set.to_countable E).measurableSet
  have h : Integrable (E.indicator (1 : α × β → ℝ)) (ν.prod ρ) :=
    (integrable_const 1).indicator hE
  have eq : (fun x ↦ ρ.real (Prod.mk x ⁻¹' E)) =
      fun x ↦ ∫ y, E.indicator (1 : α × β → ℝ) (x,y) ∂ρ := by
    funext x
    rw [← integral_indicator_one (Set.to_countable (Prod.mk x ⁻¹' E)).measurableSet]
    rfl
  rw [eq]
  exact ⟨h.integral_prod_left, (integral_indicator_one hE).symm.trans (integral_prod _ h)⟩

variable [IsProbabilityMeasure μ] [Countable Ω] [MeasurableSingletonClass Ω]

theorem benchmark_le (q n C : Nat) :
    audit μ X (benchmark μ X k q C) k C ≤
      tryout μ X q k n C + novelty μ X q k n := by
  obtain ⟨it,ht⟩ := sections (pairs μ n) (exam μ C) (failed X q k n C)
  obtain ⟨iu,hu⟩ := sections (pairs μ n) (μ.prod μ) (exposed X q k n)
  let b := audit μ X (benchmark μ X k q C) k C
  have le := integral_mono (integrable_const b) (it.add iu)
    (fun v ↦ (minimum μ X k q C).choose_spec (marks X q k v))
  rw [integral_const,probReal_univ,one_smul] at le
  simp only [Pi.add_apply,integral_add it iu] at le
  rw [tryout,novelty,ht,hu]
  exact le

def probes (m q d z : Nat) := (m+1+(q+1))*scale d z

theorem probes_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (d : Nat) :
    PolyBound (fun z ↦ probes (m z) (q z) d z) :=
  ((pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))).mul
    ((Learning.trials_poly (PolyBound.const 1) d).add (PolyBound.const 1))

theorem rate (q C d z : Nat) :
    audit μ X (benchmark μ X k q C) k C ≤
      tryout μ X q k (probes m q d z) C + 1/(scale d z : ℝ) := by
  refine (benchmark_le μ X k q (probes m q d z) C).trans (add_le_add le_rfl ?_)
  refine (novelty_le μ X k q _).trans ?_
  rw [← mul_div_assoc,mul_one]
  have pos : 0 < (scale d z : ℝ) := by exact_mod_cast scale_pos d z
  rw [div_le_div_iff₀ (by positivity) pos,one_mul,probes,Nat.cast_mul]
  exact le_add_of_nonneg_right zero_le_one

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact

module

public import Proofs.BeeKEM.Security.SelectLevelsHoldoutSplit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Holdout

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open TracePlan (Contains)
open Evidence (Stronger gather)
open Interleave (advice encode_eq)

variable {Ω I X : Type} {v : Bool → Ω → X} {p : X → Prop} {k r N L : Nat}

open Empirical (either measurable_either)
variable {J H : Type} [Fintype J] [Fintype H] [Fintype I]
    {hit : I → X → Prop} {decode : Finset I → I}

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : ℝ≥0∞} (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})

open SharedSample (compatible compatible_iff every_mass Rare)

theorem cost_union {A Y : Type} [Fintype A] [MeasurableSpace Y] (ν : Measure Y)
    (f : A → Set Y) {cost B : ℝ≥0∞} (each : ∀ a, cost * ν (f a) ≤ B) :
    cost * ν (⋃ a, f a) ≤ Fintype.card A * B := by
  refine (mul_le_mul_right (measure_iUnion_fintype_le _ _) _).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _a : A, B := sum_le_sum fun a _ ↦ each a
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem cover (comp : Compresses hit decode L) (pos : 0 < N) (room : L ≤ N) :
    compatible v n p hit N ⊆
      ⋃ T : Finset (Fin N), ⋃ b : Fin N → Bool,
        if T.card = L then success v n p hit decode T b else ∅ := by
  intro x yes
  obtain ⟨i,all⟩ := compatible_iff.mp yes
  choose b good using fun j ↦ (all j).2
  obtain ⟨T,size,works⟩ := comp N pos room (fun j ↦ v (b j) (x j))
    ⟨i,fun j ↦ (good j).2⟩
  apply Set.mem_iUnion.mpr
  refine ⟨T,Set.mem_iUnion.mpr ⟨b,?_⟩⟩
  rw [ite_eq_left size]
  exact mem_success (fun j ↦ ⟨(all j).1,(good j).1⟩) works

include meas in
theorem union_bound (comp : Compresses hit decode L) (pos : 0 < N) (room : L ≤ N)
    (low : ∀ i, c * μ (either v n (fun x ↦ p x ∧ hit i x)) ≤ μ (either v n p)) :
    c^(N-L) * Empirical.draws μ N (compatible v n p hit N) ≤
      4^N * μ (either v n p)^N := by
  refine (mul_le_mul_right (measure_mono (cover comp pos room)) _).trans ?_
  have count : (Fintype.card (Finset (Fin N)) : ℝ≥0∞) * Fintype.card (Fin N → Bool) =
      4^N := by
    simp only [Fintype.card_finset,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    norm_num
  rw [← count,mul_assoc]
  apply cost_union
  intro T
  apply cost_union
  intro b
  split
  · next eq =>
      rw [← eq]
      exact split_bound meas low decode T b
  simp

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Holdout

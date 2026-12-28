module

public import Proofs.BeeKEM.Security.SelectLevelsHoldoutPredict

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

def success (v : Bool → Ω → X) (n : Nat) (p : X → Prop) (hit : I → X → Prop)
    (decode : Finset I → I) (T : Finset (Fin N)) (b : Fin N → Bool) : Set (Fin N → Ω) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Ω) (fun j ↦ j ∈ T)) ⁻¹'
    predict v n p hit decode (fun j : {j : Fin N // j ∈ T} ↦ b j.val) {j : Fin N // j ∉ T}

theorem mem_success {T : Finset (Fin N)} {b : Fin N → Bool} {x : Fin N → Ω}
    (each : ∀ j, n ≠ 0 ∧ p (v (b j) (x j)))
    (works : ∀ j, hit (decode (fit hit (fun a : {j : Fin N // j ∈ T} ↦ v (b a.val) (x a.val)))) (v (b j) (x j))) :
    x ∈ success v n p hit decode T b := by
  apply Set.mem_iUnion.mpr
  refine ⟨fit hit (fun a : {j : Fin N // j ∈ T} ↦ v (b a.val) (x a.val)),⟨?_,rfl⟩,?_⟩
  · intro j _
    exact ⟨(each j.val).1,b j.val,(each j.val).2⟩
  intro j _
  exact ⟨(each j.val).1,b j.val,(each j.val).2,works j.val⟩

variable (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})

include meas in
theorem split_bound {c : ℝ≥0∞} (low : ∀ i, c * μ (either v n (fun x ↦ p x ∧ hit i x)) ≤
    μ (either v n p)) (decode : Finset I → I) (T : Finset (Fin N)) (b : Fin N → Bool) :
    c ^ (N - T.card) * Empirical.draws μ N (success v n p hit decode T b) ≤
      μ (either v n p) ^ N := by
  have m := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ μ) (fun j ↦ j ∈ T)
  have eq := m.measure_preimage (meas_predict meas n p hit decode (fun j : {j : Fin N // j ∈ T} ↦ b j.val)
    {j : Fin N // j ∉ T}).nullMeasurableSet
  have bound := chance (μ := μ) meas low decode (fun j : {j : Fin N // j ∈ T} ↦ b j.val) {j : Fin N // j ∉ T}
  rw [Fintype.card_subtype_compl (fun j : Fin N ↦ j ∈ T), Fintype.card_fin,
    show Fintype.card {j : Fin N // j ∈ T} = T.card from by simp,
    Nat.add_sub_of_le (show T.card ≤ N by simpa using T.card_le_univ)] at bound
  unfold Empirical.draws success
  rw [eq]
  unfold samples at bound
  convert bound using 1
  congr 5
  exact Subsingleton.elim _ _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Holdout

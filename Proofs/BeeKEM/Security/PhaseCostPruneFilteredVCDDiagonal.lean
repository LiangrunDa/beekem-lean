module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDFirstExact
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Diagonal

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

open scoped ENNReal

def length (m q : Nat → Nat) (i d : Nat) :=
  BatchFit.trials m q (Training.count m q i d) (fun _ ↦ 1) d

theorem length_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (i d : Nat) : PolyBound (length m q i d) :=
  BatchFit.trials_poly pm pq (Training.count_poly pm pq i d) (PolyBound.const 1) d

theorem length_least (m q : Nat → Nat) (i d z : Nat) : budget i z ≤ length m q i d z := by
  have h : budget i z ≤ Training.count m q i d z := by
    apply le_trans (Nat.le_add_right (budget i z) (budget i z))
    exact Nat.le_mul_of_pos_right _ (Polar.blocks_pos _)
  have up : Training.count m q i d z ≤
      Teach.capacity (m z) (q z) (Training.count m q i d z) 1 :=
    Nat.le_mul_of_pos_right _ (by omega)
  exact ((h.trans up).trans (Nat.le_add_right _ (z+1))).trans
    (Nat.le_mul_of_pos_left _ (scale_pos d z))

def rejected {m t : Nat} (q k B : Nat) (Y : Fin t → Trace m) : Bool :=
  decide (B ≤ 2 * First.sizeAt q k Y)

theorem ready (m q : Nat → Nat) (i d z k : Nat)
    (Y : Fin (length m q i d z) → Trace (m z))
    (ok : rejected (q z) k (budget i z) Y = false) :
    let C := plans m q i d z k
    (C.field.data Y (C.label k _ Y) (Common.all (m z))).WalletPairs k := by
  intro C
  have fit := lt_of_not_ge (of_decide_eq_false ok)
  have le := length_least m q i d z
  have yes := First.below (show First.sizeAt (q z) k Y < length m q i d z by omega) le_rfl
  obtain ⟨clear,thin⟩ := over yes
  have good := ((to_profiles thin clear).mono
    (show First.sizeAt (q z) k Y + First.sizeAt (q z) k Y + 1 ≤ budget i z by omega)).good
  have plenty : length m q i d z < 2 ^ Peel.passes m q (rates i) (fun _ ↦ 1) d z :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))
      (Peel.enough m q (rates i) (fun _ ↦ 1) d z)
  exact good.proper (Y := Y) (fun j ↦ Or.inl (Set.mem_range_self j))
    (VCD.positive i z) plenty (Peel.positive m q (fun _ ↦ 1) (VCD.positive i) d z)

theorem trained {w : Nat} (pw : 0 < w) (m q : Nat → Nat) (i d z k : Nat)
    (Y : Fin w → Trace (m z)) :
    mean (risk (t := length m q i d z) (plans m q i d z k) k Y) ≤
      Tally.portion (fun s : Fin (w ^ length m q i d z) ↦
        rejected (q z) k (budget i z) (list Y s)) + 1 / (2:ℝ)^(z+1) + 1 / (scale d z:ℝ) := by
  classical
  have prob : IsProbabilityMeasure (finite (Fin w)) := by
    constructor
    simp [finite,Measure.uniformOfFinset_apply,ENNReal.div_self,pw.ne']
  let C := plans m q i d z k
  let E := fun s : Fin (w ^ length m q i d z) ↦ rejected (q z) k (budget i z) (list Y s)
  have eq : Matched (finite (Fin w)) id id := fun _ ↦ rfl
  rw [mean_iff E]
  refine generalize pw (scale_pos d z) (code_size (m z) (q z) (Training.count m q i d z) 1).le
    eq (missed C k Y) (z+1) (fun s ↦ encode 1 (union C k (list Y s))) _
    (fun s ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s) ?_
  intro s j no
  apply le_of_eq
  symm
  apply Set.indicator_of_mem
  apply Bool.eq_true_of_not_eq_false
  intro ok
  exact no ⟨_,(Prune.between_iff k).mpr (union_between (ready m q i d z k (list Y s) ok) j)⟩

section One

variable {Ω : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w M : Nat} {g : Fin w → Ω}

noncomputable def chance (μ : Measure Ω) (X : Ω → Trace M) (q k B t : Nat) :=
  (First.drawsOf μ t).real {s | rejected q k B (X ∘ s) = true}

theorem chance_eq (src : MeasurePreserving g (finite (Fin w)) μ) (X : Ω → Trace M)
    (q k B t : Nat) :
    chance μ X q k B t =
      Tally.portion (fun s : Fin (w^t) ↦ rejected q k B (list (X ∘ g) s)) := by
  have allDraw := measurePreserving_pi (fun _ : Fin t ↦ finite (Fin w))
    (fun _ ↦ μ) (f := fun _ ↦ g) (fun _ ↦ src)
  have split := Lottery.AddressSampler.finite_preserving
    (finFunctionFinEquiv.symm : Fin (w^t) ≃ (Fin t → Fin w))
  rw [Learning.Meter.Generator.finite_array] at split
  rw [Training.portion,chance,First.drawsOf,← (allDraw.comp split).measureReal_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  rfl

theorem markov (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Trace M)
    (q k B t : Nat) :
    B * chance μ X q k B t ≤ 2 * First.expected μ X q k t := by
  let E := {v : Fin t → Ω | rejected q k B (X ∘ v) = true}
  have int : Integrable (E.indicator (1 : (Fin t → Ω) → ℝ)) (First.drawsOf μ t) :=
    (integrable_const _).indicator (Set.to_countable _).measurableSet
  have le (v : Fin t → Ω) :
      B * E.indicator 1 v ≤ 2 * (First.sizeAt q k (X ∘ v) : ℝ) := by
    by_cases high : v ∈ E
    · rw [Set.indicator_of_mem high,Pi.one_apply,mul_one]
      exact_mod_cast (of_decide_eq_true high : B ≤ 2 * First.sizeAt q k (X ∘ v))
    rw [Set.indicator_of_notMem high,mul_zero]
    positivity
  have h := integral_mono (int.const_mul B) ((First.integrable μ X q k t).const_mul 2) le
  rw [integral_const_mul,integral_const_mul,integral_indicator_one
    (Set.to_countable E).measurableSet] at h
  exact h

end One

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Diagonal

module

public import Proofs.BeeKEM.PPT.Frontier.CopyPutBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Live Live.Wide Live.Wide.Select
open MeasureTheory IdealSecret Batch.Path
open Lottery.AddressSampler (finite)
open Lottery.Retry (mean)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

private theorem lift_refresh {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {g : A × B → A} (h : MeasurePreserving g (μ.prod ν) μ) (ρ : Measure C) [SFinite ρ] :
    MeasurePreserving (fun t : (A × C) × B ↦ (g (t.1.1,t.2),t.1.2))
      ((μ.prod ρ).prod ν) (μ.prod ρ) :=
  (h.prod (MeasurePreserving.id ρ)).comp (Sources.exchange μ ρ ν)

theorem put_law {P : Suite} [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit) (n : Nat) {m q h : Nat} (a : Wide.Address m q h) :
    MeasurePreserving (fun t ↦ put t.1 a t.2)
      ((Plain.reserve S n m q h).prod S.pairs) (Plain.reserve S n m q h) := by
  have labels := FiniteRefresh.preserving (fun _ : Wide.Address m q h ↦ S.pairs) a
  have keys := lift_refresh labels (rowsLaw S m q h)
  have block := lift_refresh keys (Position.block (uniform n) (q+1))
  exact lift_refresh (lift_refresh block (uniform n)) (Plain.grid n q h)

private theorem integral_mean {n : Nat} (f : Fin n → ℝ) :
    (∫ i, f i ∂finite (Fin n)) = mean f := by
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, finite, Measure.uniformOfFinset_apply_singleton_of_mem
    (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum, mean, div_eq_inv_mul]

private theorem refresh_mean {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [Countable A] [MeasurableSingletonClass A] {μ : Measure A} {ν : Measure B}
    [SFinite μ] [SFinite ν] {g : A × B → A} (h : MeasurePreserving g (μ.prod ν) μ)
    {n m : Nat} {x : Fin n → A} {y : Fin m → B}
    (hx : MeasurePreserving x (finite (Fin n)) μ) (hy : MeasurePreserving y (finite (Fin m)) ν)
    (f : A → ℝ) :
    (mean fun j ↦ mean fun i ↦ f (g (x j,y i))) = mean fun j ↦ f (x j) := by
  have joint := h.comp (hx.prod hy)
  have calc_integral {α : Type} [MeasurableSpace α] {ρ : Measure α} {e : α → A}
      (law : MeasurePreserving e ρ μ) : (∫ u, f (e u) ∂ρ) = ∫ v, f v ∂μ := by
    rw [← integral_map law.measurable.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
      law.map_eq]
  have eq := (calc_integral joint).trans (calc_integral hx).symm
  rw [integral_prod _ Integrable.of_finite] at eq
  simpa only [integral_mean, Function.comp_apply, Prod.map_apply] using eq

variable {P : Nat → Suite} {bits : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem pairAt_law (S : Setup P bits) (z : Nat) :
    MeasurePreserving (pairAt S z) (finite (Fin (2 ^ (S.pairs z).length))) (S.S z).pairs :=
  (Setup.exact_distribution (S.pairs z)).comp
    (Lottery.AddressSampler.finite_preserving (Lottery.AddressSampler.rank _).symm)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem put_mean (S : Setup P bits) (m q : Nat → Nat) (z : Nat)
    (a : Wide.Address (m z) (q z) (Varying.height q z))
    (f : Plain.Tapes P bits m q (Varying.height q) z → ℝ) :
    (mean fun j ↦ mean fun i ↦ f (put (Training.side S m q z j) a (pairAt S z i))) =
      mean fun j ↦ f (Training.side S m q z j) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact refresh_mean (put_law (S.S z) (bits z) a)
    (Training.side_law S m q z) (pairAt_law S z) f

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

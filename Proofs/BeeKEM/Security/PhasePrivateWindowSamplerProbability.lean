module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler

section Probability

variable {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w d e n : Nat}

theorem mean_equiv (b : Fin n ≃ Fin w) (g : Fin w → ℝ) :
    mean (fun j ↦ g (b j)) = mean g := by
  have card : n = w := by simpa only [Fintype.card_fin] using Fintype.card_congr b
  rw [mean,Equiv.sum_comp,mean,card]

theorem amplify (hp : 0 < w) (hd : 0 < d) (p : Ω → Fin w → Bool) (e : Nat)
    (meas : ∀ R : (Fin w → Bool) → Prop, MeasurableSet {x | R (p x)}) :
    mean (fun v : Fin (w^(d*e)) ↦
      μ.real {x | ∀ i, p x (finFunctionFinEquiv.symm v i) = false}) ≤
    μ.real {x | ¬ Lottery.Retry.Dense d (p x)} + 1/(2:ℝ)^e := by
  classical
  apply Lottery.Retry.Compile.except μ (Nat.pow_pos hp) (by positivity) _ _
    (meas fun u ↦ ¬ Lottery.Retry.Dense d u)
    (fun v ↦ meas fun u ↦ ∀ i, u (finFunctionFinEquiv.symm v i) = false)
  intro x hx
  have rich : Lottery.Retry.Dense d (p x) := not_not.mp hx
  have prob := Lottery.Retry.count hd rich e
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Finset.sum_boole]
  change ((Lottery.Retry.failed (p x) (d*e)).card : ℝ) ≤ _
  rw [← mul_div_assoc,mul_one]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2^e)).mpr
  rw [mul_comm]
  exact_mod_cast prob

end Probability

theorem observation {P : Suite} {m q h n : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    (a : Nat) (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (X : Derived.Tagged P n m q) (b : Bool) (R : Transcript (User m) → Prop) :
    MeasurableSet {ω | R (Joint.run a D f X ω b)} := by
  apply FreshTape.sections
  intro x
  exact ((D.derived f).measurable_run (X (Derived.tags x)) a (fun _ ↦ b)
    (fun t ↦ R (Public.visible t))).preimage (measurable_const.prodMk measurable_id)

variable (G : Sampler m q r s L W)

def probe (z : Nat) (j : Fin (count r z)) (a : Nat) (x : Transcript (User (m z)))
    (v : Fin (count s z)) : Bool :=
  (List.finRange (L z)).any fun i ↦
    Common.fits (Common.all (m z)) a x
      (Traffic.Guard.guarded (G.rows z j a v) (G.field z j a) i x)

theorem probe_iff (z : Nat) (j : Fin (count r z)) (a : Nat) (x : Transcript (User (m z)))
    (v : Fin (count s z)) :
    G.probe z j a x v = true ↔ G.Hit z j a x v := by
  simp only [probe, List.any_eq_true, List.mem_finRange, true_and,Common.fits_iff,
    Hit, Book.registered]

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window

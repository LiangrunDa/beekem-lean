module

public import Proofs.BeeKEM.Security.PhasePrivateSinglePlayer
public import Proofs.BeeKEM.Security.PhaseJoin
public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProbability

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount magnitude)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune.Sampling (Setup)
open Window
open Window.Sampler.Bucket (half up down half_poly)

variable {P : Nat → Suite} {bits m q h r N : Nat → Nat} {σ : Nat → Type}

variable (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

theorem join_mean {bits q : Nat → Nat} {z : Nat}
    (a : Fin (count r z) → ℝ) (g : Fin (count (Extra.width r (coins bits q)) z) → ℝ)
    (eq : ∀ i, a i / (half (q z) : ℝ) =
      mean fun v ↦ g (Extra.join r (coins bits q) z (i,v))) :
    mean a = (half (q z) : ℝ) * mean g := by
  have pos : 0 < (half (q z) : ℝ) := by exact_mod_cast (schedule (q z)).positive
  rw [mul_comm, ← div_eq_iff pos.ne', Extra.split]
  simp only [← eq]
  simp only [mean, ← Finset.sum_div]
  rw [div_right_comm]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (S : Setup P bits) (hh : ∀ z, 0 < h z)

theorem raw_total (q : Nat → Nat) (z k : Nat) :
    totalRaw m q h hh S A z k =
      (half (q z) : ℝ) * totalRaw m q h hh S (raw q A k) z k := by
  unfold totalRaw Randomize.avg Residual.rawTotal
  apply join_mean (bits := bits) (q := q) (r := r)
  intro i
  simp only [raw_value]
  refine (Phase.raw_rate (schedule (q z)) _ _ _ _ _ (Actor.originals_limit q (fix A i.val) z)).trans ?_
  rw [← Sampler.mean_equiv (code bits q z)]
  rfl

theorem flex_total (z k : Nat) :
    totalFlex hh S T z k = (half (q z) : ℝ) * totalFlex hh S (flex T k) z k := by
  unfold totalFlex Randomize.avg Residual.flexTotal
  apply join_mean (bits := bits) (q := q) (r := r)
  intro i
  simp only [funext (flex_value T k z i _)]
  refine (Phase.flex_rate (schedule (q z)) _ _ _ _ _ _ _ (Actor.tagged_limit (fix T i.val) z)).trans ?_
  rw [← Sampler.mean_equiv (code bits q z)]
  rfl

theorem raw_ki (q : Nat → Nat) (z k : Nat) :
    rawKI S hh A q z k = (half (q z) : ℝ≥0∞) * rawKI S hh (raw q A k) q z k := by
  rw [raw_eq,raw_eq,magnitude,magnitude,raw_total A S hh q z k,abs_mul,
    Nat.abs_cast,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

theorem flex_ki (z k : Nat) :
    flexKI S hh T z k = (half (q z) : ℝ≥0∞) * flexKI S hh (flex T k) z k := by
  rw [flex_eq,flex_eq,magnitude,magnitude,flex_total T S hh z k,abs_mul,
    Nat.abs_cast,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

end Proofs.BeeKEM.Security.Live.Phase.Private.Single

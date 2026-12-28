module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBucketProduct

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

namespace Sampler.Bucket

open Pack.Labeling (Buckets Limits Site)
open Joint (limits)
open Joint.Meter.Color (Lookup)
open Peel.Product
open Lottery.Retry (Dense hits)

variable {m q n W w d : Nat} (D : Buckets m q n)
    (g : Fin n → Fin (2^w) → Bool)

def table (v : Fin (2^(w*n))) : Online m q 1 where
  initial _ u := Fraction.applyBits D (draw g v) (.inl u)
  read _ i xs := Fraction.applyBits D (draw g v) (.inr (i,xs))

theorem rule (v : Fin (2^(w*n))) :
    Prune.ruleAt (table D g v) 0 = Fraction.applyBits D (draw g v) := by
  funext site
  cases site <;> rfl

def Sufficient (T : Limits m q) (d : Nat) : Prop :=
  D.Separated T ∧
    1 / (d : ℝ) ≤ ∏ i ∈ Fraction.pins D T, chance (g i) (D.marked T i)

theorem sample {F : Feature m q W} {a : Nat} {t : Transcript (User m)}
    (p : Fin (2^(w*n)) → Bool) (pos : 0 < d)
    (enough : Sufficient D g (limits F a t) d)
    (ok : ∀ v, Between F a (table D g v) 0 t → p v = true) :
    Dense d p := by
  let T := limits F a t
  let f := correct g (Fraction.pins D T) (D.marked T)
  have more : hits f ⊆ hits p := by
    intro v hv
    have pins : ∀ i ∈ Fraction.pins D T, draw g v i = D.marked T i :=
      of_decide_eq_true (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok v ?_⟩
    rw [between_iff_fit,rule]
    exact (Fraction.fit_iff D T enough.1 _).mpr pins
  have le : 1 / (d : ℝ) ≤ ((hits f).card : ℝ) / (↑(2^(w*n) : Nat) : ℝ) := by
    rw [show f = correct g (Fraction.pins D T) (D.marked T) from rfl,product]
    exact enough.2
  have lower := (div_le_div_iff₀ (by positivity : (0 : ℝ) < d) (by positivity)).mp le
  rw [one_mul,mul_comm _ (d : ℝ)] at lower
  exact (show 2^(w*n) ≤ d * (hits f).card by exact_mod_cast lower).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card more))

end Sampler.Bucket

end Proofs.BeeKEM.Security.Live.Phase.Private.Window

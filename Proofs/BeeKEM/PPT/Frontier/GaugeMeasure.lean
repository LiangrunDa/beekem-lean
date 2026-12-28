module

public import Proofs.BeeKEM.PPT.Frontier.GaugeScore

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

namespace Gauge

open Tally (factor coins independent)
open scoped NNReal

noncomputable def change (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) :
    Residual.Amount :=
  fun z k ↦ totalFlex (Varying.positive q) S T z k -
    totalFlex (Varying.positive q) S (independent S q T) z k

def Exact (p : Inputs S W m q r) (T : Phase.Private.Tagged P bits m q σ r)
    (t : PPT.Test) : Prop :=
  ∀ z, (factor m q z : ℝ)^2 * (score p t z : ℝ) = energy q (change S T) z

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in

theorem exact_probe {f : Tally.Reader} (p : Inputs S W m q r) (eq : Tally.Represents S W T f) :
    Exact p T (probe p (coins S m q r) f) := by
  intro z
  rw [score_eq,energy,energy,← mul_div_assoc,Finset.mul_sum]
  refine congrArg (· / _) (Finset.sum_congr rfl (fun i _ ↦ ?_))
  rw [← mul_pow,eq z _ (index_pos q z _) (index_le q z _)]
  rfl

include b in
theorem build (client : FlexClient (channel S W m) W T) :
    ∃ t : PPT.Test, Cslib.Crypto.IsPPTTest t ∧ Exact p T t := by
  obtain ⟨f,fast,eq⟩ := client.pair_reader b
  exact ⟨_,probe_time p (Tally.coins_time p) fast,exact_probe p eq⟩

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in

theorem Exact.le {t : PPT.Test} (eq : Exact p T t) (z k : Nat) (pos : 1 ≤ k) (le : k ≤ q z+2) :
    change S T z k ^ 2 ≤ (span q z : ℝ) * ((factor m q z : ℝ)^2 * (score p t z : ℝ)) := by
  rw [eq z]
  exact square_le _ _ _ pos le

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in

theorem Exact.iff_small {t : PPT.Test} (eq : Exact p T t) :
    Cslib.Crypto.Negligible (score p t) ↔ UniformSmall (magnitude (Family.cut q (change S T))) := by
  rw [PPT.negligible_iff,← energy_iff (bounded p.size.queries)]
  have mult (z : Nat) : ENNReal.ofReal (energy q (change S T) z) =
      ↑(factor m q z ^ 2 : Nat) * (score p t z : ℝ≥0∞) := by
    rw [← eq z,← Nat.cast_pow,ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast,← ENNReal.coe_nnreal_eq]
  simp only [mult]
  constructor
  · have poly := Tally.factor_poly (bounded p.size.members) (bounded p.size.queries)
    exact fun small ↦ small.mul_poly (show PolyBound (fun z ↦ factor m q z ^ 2) by
      simp only [pow_two]
      exact poly.mul poly)
  intro small
  refine small.mono fun z ↦ le_mul_of_one_le_left zero_le ?_
  have pos := Tally.factor_pos m q z
  exact_mod_cast one_le_pow₀ pos

end Gauge

end Proofs.BeeKEM.Security.PPT.Frontier.Fields

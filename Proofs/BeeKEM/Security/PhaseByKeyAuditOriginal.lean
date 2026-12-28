module

public import Proofs.BeeKEM.Security.PhaseByKeyAuditWeight

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey.Audit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h N B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Pack.Keyed (Policy)
open Auto (Budget serial mixedRun)
open Residual (Amount rawTotal flexTotal magnitude)

variable (J : Cuts q N) (U : Tagged P bits m q h N B)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (C : Audit bits q N)

def Rare : Prop := UniformSmall (magnitude (averageChecked J U hh K e S f A C))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

local notation "Ω" => fun z ↦ Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))
local notation "ν" => fun z ↦ law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))

theorem averageChecked_le_bad (z k : Nat) (bad : Fin (N z) → Set (Ω z))
    (ok : ∀ i s ω, ω ∉ bad i → (C z k (serial i (overwrite s (fun j : Fin ((J z).left i) ↦ ω.2 j.val))) = true ∨
        Game.Accept k true (mixedRun J hh K e f A z k i ω)) →
      provided J U hh K e f A z k i s ω) :
    averageChecked J U hh K e S f A C z k ≤ mean (fun i ↦ (ν z).real (bad i)) := by
  rw [averageChecked_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
  have le (s) : mixedRate J U hh K e S f A C z k i s ≤ (ν z).real (bad i) := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    exact fun ω miss ↦ by_contra fun h ↦ miss.2 (ok i s ω h miss.1)
  refine (integral_mono Integrable.of_finite (integrable_const ((ν z).real (bad i)))
    le).trans_eq ?_
  simp

variable {J U hh K e f A S C}

theorem Rare.of_original
    (bad : ∀ z : Nat, Nat → Fin (N z) → Set (Ω z))
    (ok : ∀ z k, 1 ≤ k → ∀ i s ω, ω ∉ bad z k i →
      (C z k (serial i (overwrite s (fun j : Fin ((J z).left i) ↦ ω.2 j.val))) = true ∨
        Game.Accept k true (mixedRun J hh K e f A z k i ω)) →
      provided J U hh K e f A z k i s ω)
    (rare : UniformSmall (Residual.magnitude fun z k ↦ mean (fun i ↦ (ν z).real (bad z k i)))) :
    Rare J U hh K e S f A C := by
  refine UniformSmall.mono rare fun z k hk ↦ ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_nonneg (averageChecked_nonneg J U hh K e S f A C z k)]
  exact (averageChecked_le_bad J U hh K e S f A C z k (bad z k) (ok z k hk)).trans
    (le_abs_self _)

variable {d : Nat → Nat}

theorem Low.of_rare (pos : ∀ z, 1 ≤ d z) (pol : PolyBound d)
    (cost : Active J U hh K e S f A C (fun z _ _ ↦ d z))
    (rare : Rare J U hh K e S f A C) : Low J U hh K e S f A C := by
  refine (UniformSmall.mul_poly rare pol).mono fun z k hk ↦ ?_
  rw [magnitude, magnitude, abs_of_nonneg (averageLoss_nonneg J U hh K e S f A C z k),
    abs_of_nonneg (averageChecked_nonneg J U hh K e S f A C z k),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold averageLoss averageChecked mean
  rw [← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun r _ ↦ ?_)) (Nat.cast_nonneg _)
  unfold loss checkedRate
  split
  · exact le_mul_of_one_le_left measureReal_nonneg (by exact_mod_cast pos z)
  · rename_i off
    exact cost.local_bound z k hk r (Bool.eq_false_iff.mpr off)

theorem Low.of_bits (log : Cover.Logarithmic d)
    (read : ∀ z k, 1 ≤ k → ∀ r, C z k r = false → 0 < stageScored J U hh K e S f A z k r →
      ∀ t, Public.ReadsBits (stage (J z) k r (A z t)) (d z))
    (rare : Rare J U hh K e S f A C) : Low J U hh K e S f A C :=
  Low.of_rare (d := fun z ↦ 2^(d z)) (fun _ ↦ Nat.one_le_pow _ _ (by decide))
    (Cover.log_iff.mp log) (fun z k hk r off pos ↦ Filter.Eventually.of_forall fun x ↦
      (read z k hk r off pos (Derived.tags x)).branching) rare

end Proofs.BeeKEM.Security.Live.Phase.ByKey.Audit

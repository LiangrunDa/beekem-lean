module

public import Proofs.BeeKEM.Security.PhaseLearningFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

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
variable {m q h N w p t : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (Amount magnitude)
open ByKey (Audit)

def trials (p : Nat → Nat) (d z : Nat) : Nat := p z * z^(d+1) + 1

theorem trials_pos (p : Nat → Nat) (d z : Nat) : 0 < trials p d z := Nat.succ_pos _

theorem trials_poly (pp : PolyBound p) (d : Nat) : PolyBound (trials p d) :=
  (pp.mul (n := fun z ↦ z^(d+1)) ⟨d+1,0,fun _ _ ↦ le_rfl⟩).add (PolyBound.const 1)

theorem trials_le (p : Nat → Nat) (d : Nat) :
    Accuracy (d+1) (fun z _ ↦ ENNReal.ofReal (p z / ((trials p d z+1 : Nat) : ℝ))) := by
  refine ⟨0,fun z _ _ _ ↦ ?_⟩
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,mul_comm]
  exact_mod_cast (show p z * z^(d+1) ≤ trials p d z + 1 from Nat.le_add_right _ 2)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {J : Cuts q N} {R : Tagged P bits m q h N w}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {C : Audit bits q N} {err : Amount}

theorem Fits.accuracy (ok : Fits J R hh K e S f A C p err) (pw : ∀ z, 0 < w z)
    (small : UniformSmall (magnitude err)) (d : Nat) :
    Accuracy d (magnitude (loss J R hh K e S f A C pw (trials_pos p d))) := by
  refine ((small.accuracy _).add (trials_le p d)).mono ?_
  intro z k hk
  rw [magnitude, magnitude, abs_of_nonneg (loss_nonneg J R hh K e S f A C pw _ z k),
    ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((ok.bound pw (trials_pos p d) z k hk).trans
    (add_le_add (le_abs_self _) le_rfl))

end Proofs.BeeKEM.Security.Live.Phase.Learning

module

public import Proofs.BeeKEM.Security.PhaseAutoAverage
public import Proofs.BeeKEM.Security.CommonReduction

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (Amount magnitude)

variable {a r u : Amount} {cost : Bool → Amount}

theorem charge_small (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (tiny : UniformSmall (magnitude a)) :
    UniformSmall (magnitude (charge L q h a)) := by
  have c := Common.scale (a := charge L q h a) (g := fun _ _ ↦ 0) pq ph pl tiny
    (fun _ _ _ ↦ (zero_add _).symm)
  simpa only [Residual.Close,sub_zero] using c

theorem restore (pos : ∀ z, 0 < N z) (pn : PolyBound N)
    (tiny : UniformSmall (magnitude fun z k ↦ a z k / (N z : ℝ))) :
    UniformSmall (magnitude a) := by
  apply (tiny.mul_poly pn).mono
  intro z k _
  rw [magnitude, magnitude, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← Nat.abs_cast (N z), ← abs_mul, Nat.abs_cast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (pos z).ne')]

theorem Estimate.rare (bound : Estimate N q h L a cost r u)
    (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (pos : ∀ z, 0 < N z) (pn : PolyBound N) (rare : UniformSmall (magnitude r))
    (test : UniformSmall (magnitude (cost false))) :
    UniformSmall (magnitude a) := by
  apply restore pos pn
  apply (rare.add (charge_small pq ph pl test)).mono
  intro z k hk
  simp only [magnitude, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((bound z k hk).reduced.trans
    (add_le_add (le_abs_self _) le_rfl))

theorem Estimate.low (bound : Estimate N q h L a cost r u)
    (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (pos : ∀ z, 0 < N z) (pn : PolyBound N) (low : UniformSmall (magnitude u))
    (test : ∀ b, UniformSmall (magnitude (cost b))) :
    UniformSmall (magnitude a) := by
  apply restore pos pn
  have c := fun b ↦ charge_small pq ph pl (test b)
  apply (low.add ((c false).add (c true))).mono
  intro z k hk
  simp only [magnitude, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_add (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact ENNReal.ofReal_le_ofReal ((bound z k hk).covered.trans
    (add_le_add (le_abs_self _) le_rfl))

end Proofs.BeeKEM.Security.Live.Phase.Auto

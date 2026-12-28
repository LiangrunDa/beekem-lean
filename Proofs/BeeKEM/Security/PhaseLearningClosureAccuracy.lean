module

public import Proofs.BeeKEM.Security.PhaseLearningClosureFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure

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
variable {m q h N w p t B W : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Lottery.AddressSampler (finite)

open HeldOut (Exact)

variable {J : Cuts q N} {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {C : Plans bits m q N B W} {err : Amount}
    {X : Drawers P m q h w}
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem Supported.accuracy (ok : Supported J hh K e S f A C err)
    (lim : ∀ z u, Game.QueryBound (A z u) (q z+1))
    (pw : ∀ z, 0 < w z) (src : Exact X S) (pp : PolyBound (budget m q B W))
    (small : UniformSmall (magnitude err)) (d : Nat) :
    Accuracy d (magnitude (loss J hh K e S f A C X pw (trials (budget m q B W) d))) := by
  have rare := small.mul_poly ((trials_poly pp d).add (PolyBound.const 1))
  refine ((rare.accuracy _).add (trials_le (budget m q B W) d)).mono ?_
  intro z k hk
  rw [magnitude, magnitude, abs_of_nonneg (loss_nonneg J hh K e S f A C X pw _ z k),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((ok.bound lim pw src _ z k hk).trans
    (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)) le_rfl))

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure

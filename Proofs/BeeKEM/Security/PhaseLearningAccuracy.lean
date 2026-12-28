module

public import Proofs.BeeKEM.Security.PhaseLearningValidation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.HeldOut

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
variable {m q h N w p t B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Lottery.AddressSampler (finite)

variable {J : Cuts q N} {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {C : Audit bits q N} {err : Amount}
    {X : Drawers P m q h w} {U : Nat → ByKey.Tagged P bits m q h N B}

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem Certified.accuracy {d : Nat} {F : Method bits m q N (trials p d)}
    (cert : Certified J hh K e S f A C F p err)
    (lim : ∀ z u, Game.QueryBound (A z u) (q z+1))
    (pw : ∀ z, 0 < w z) (src : Exact X S) (small : UniformSmall (magnitude err))
    (real : Realizes J hh K e f A F X U) :
    Accuracy d (magnitude (loss J hh K e S f A C U w (trials p d))) := by
  refine ((small.accuracy _).add (trials_le p d)).mono ?_
  intro z k hk
  rw [magnitude, magnitude, abs_of_nonneg (loss_nonneg J hh K e S f A C U w _ z k),
    ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((cert.bound lim pw src real z k hk).trans
    (add_le_add (le_abs_self _) le_rfl))

end Proofs.BeeKEM.Security.Live.Phase.Learning.HeldOut

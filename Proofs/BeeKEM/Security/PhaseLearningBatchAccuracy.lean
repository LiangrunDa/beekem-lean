module

public import Proofs.BeeKEM.Security.PhaseLearningBatchFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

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

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (C : Plans bits m q N B W)
    (X : Drawers P m q h w)

def Learns : Prop := ∀ d, Accuracy (d+2)
  (fun z k ↦ ENNReal.ofReal (empirical J hh K e f A C X (trials m q B W d) z k))

variable {J hh K e f A C X} {err : Amount}
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem Teachable.learns (ok : Teachable J hh K e S f A C err)
    (lim : ∀ z u, Game.QueryBound (A z u) (q z+1))
    (pw : ∀ z, 0 < w z) (src : Exact X S)
    (pm : PolyBound m) (pq : PolyBound q) (pb : PolyBound B) (pwf : PolyBound W)
    (rare : UniformSmall (magnitude err)) : Learns J hh K e f A C X := by
  intro d
  refine ((rare.mul_poly (trials_poly pm pq pb pwf d)).accuracy _).mono ?_
  intro z k hk
  rw [magnitude,← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((ok.empirical_le lim pw src _ z k hk).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)))

theorem Learns.accuracy (ok : Learns J hh K e f A C X)
    (lim : ∀ z u, Game.QueryBound (A z u) (q z+1))
    (pw : ∀ z, 0 < w z) (src : Exact X S) (d : Nat) :
    Accuracy d (magnitude (loss J hh K e S f A C X pw (trials m q B W d))) := by
  refine (((ok d).add (tail.accuracy _)).add (inverse d)).mono ?_
  intro z k _
  rw [magnitude,abs_of_nonneg (loss_nonneg J hh K e S f A C X pw _ z k)]
  refine (ENNReal.ofReal_le_ofReal (bound (C := C) (J := J) (f := f) (hh := hh)
    (K := K) (e := e) lim pw src d z k)).trans ?_
  exact ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

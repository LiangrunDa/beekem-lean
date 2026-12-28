module

public import Proofs.BeeKEM.Security.PhaseLearningJointClose
public import Proofs.BeeKEM.Security.PhaseLearningPruneFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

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

open Wide.Select.Lottery.Retry (mean_const)

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (C : Plans bits m q N B W)
    (X : Drawers P m q h w)

noncomputable def remainder (pw : ∀ z, 0 < w z) (t : Nat → Nat) : Amount :=
  Randomize.avg (size (widthOf bits q w) t) fun i ↦
    Joint.averageBalance J (ByKey.lift (fit P h C (Joint.records J hh K e f A X)
      (width_pos bits q pw) t i)) hh K e S f A

theorem mean_abs_le {u : Nat} {a b : Fin u → ℝ} (le : ∀ i, |a i| ≤ b i) :
    |mean a| ≤ mean b := by
  rw [mean,abs_div,Nat.abs_cast,mean]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ le i)) (Nat.cast_nonneg _)

theorem remainder_le (pw : ∀ z, 0 < w z) (t : Nat → Nat) (z k : Nat) :
    |remainder J hh K e S f A C X pw t z k| ≤ loss J hh K e S f A C X pw t z k := by
  unfold remainder loss Randomize.avg Joint.averageBalance Joint.averageRisk
  apply mean_abs_le
  intro i
  apply mean_abs_le
  intro d
  exact Joint.balance_le _ _ _ _ _ _

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

module

public import Proofs.BeeKEM.Security.PhaseByKeyAuditMixed
public import Proofs.BeeKEM.Security.PhaseAutoZero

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
open Auto (Budget)
open Residual (Amount rawTotal flexTotal magnitude)

abbrev Fees (bits q N : Nat → Nat) :=
  ∀ z, Nat → Seed (bits z) (N z) (q z+1) → Nat

variable (J : Cuts q N) (U : Tagged P bits m q h N B)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (C : Audit bits q N)
    (d : Fees bits q N)

def Active : Prop :=
  ∀ z k, 1 ≤ k → ∀ r, C z k r = false → 0 < stageScored J U hh K e S f A z k r →
    ∀ᵐ x ∂draws (S z) (m z) (q z) (h z),
      Public.Branching (stage (J z) k r (A z (Derived.tags x))) (d z k r)

noncomputable def weighted : Amount := fun z k ↦ mean fun r ↦
  if C z k r then stageMiss J U hh K e S f A z k r
  else min 1 ((d z k r : ℝ) * stageScored J U hh K e S f A z k r)

theorem loss_nonneg (z k : Nat) (r : Seed (bits z) (N z) (q z+1)) :
    0 ≤ loss J U hh K e S f A C z k r := by
  unfold loss
  split <;> exact measureReal_nonneg

theorem averageLoss_nonneg (z k : Nat) :
    0 ≤ averageLoss J U hh K e S f A C z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ loss_nonneg J U hh K e S f A C z k _) (Nat.cast_nonneg _)

theorem checked_nonneg (z k : Nat) (r : Seed (bits z) (N z) (q z+1)) :
    0 ≤ checkedRate J U hh K e S f A C z k r := by
  unfold checkedRate
  split <;> exact measureReal_nonneg

theorem averageChecked_nonneg (z k : Nat) :
    0 ≤ averageChecked J U hh K e S f A C z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ checked_nonneg J U hh K e S f A C z k _) (Nat.cast_nonneg _)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {J U hh K e S f A C d}

theorem Active.local_bound (cost : Active J U hh K e S f A C d)
    (z k : Nat) (hk : 1 ≤ k) (r : Seed (bits z) (N z) (q z+1)) (off : C z k r = false) :
    stageError J U hh K e S f A z k r ≤
      (d z k r : ℝ) * stageScored J U hh K e S f A z k r := by
  rcases (show 0 ≤ stageScored J U hh K e S f A z k r from measureReal_nonneg).eq_or_lt with hz | pos
  · have le := stage_le J U hh K e S f A (Budget.full J A) z k r
    rw [← hz,mul_zero] at le ⊢
    exact le
  exact Pack.Profile.fan (Policy.profile (U z k r)) (f z) _ (S z) k _ (cost z k hk r off pos)

theorem Active.average (cost : Active J U hh K e S f A C d)
    (z k : Nat) (hk : 1 ≤ k) :
    averageLoss J U hh K e S f A C z k ≤ weighted J U hh K e S f A C d z k := by
  refine Common.Sample.mean_le fun r ↦ ?_
  unfold loss
  split
  · exact le_rfl
  · rename_i off
    refine le_min ?_ (cost.local_bound z k hk r (Bool.eq_false_iff.mpr off))
    exact measureReal_le_one

theorem Low.of_weighted (cost : Active J U hh K e S f A C d)
    (small : UniformSmall (magnitude (weighted J U hh K e S f A C d))) :
    Low J U hh K e S f A C := by
  refine small.mono fun z k hk ↦ ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_nonneg (averageLoss_nonneg J U hh K e S f A C z k)]
  exact (cost.average z k hk).trans (le_abs_self _)

end Proofs.BeeKEM.Security.Live.Phase.ByKey.Audit

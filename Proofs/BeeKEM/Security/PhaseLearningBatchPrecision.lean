module

public import Proofs.BeeKEM.Security.PhaseLearningBatchAt

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Diagonal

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

def Attains (d : Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, AtSize k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun i ↦ stage (J z) k u (A z i)) (S z) (C z k u)
      (trials m q B W d z) (b u)) ∧ mean b ≤ err z k

variable {J hh K e S f A C X} {err : Amount} {d : Nat}
variable (lim : ∀ z u, Game.QueryBound (A z u) (q z+1)) (pw : ∀ z, 0 < w z)
    (src : Exact X S)

theorem Attains.of_full
    (good : ∀ z k, 1 ≤ k → ∀ u, Works k (C z k u) (trials m q B W d z)
      (Set.range (Joint.outputs J hh K e f A z k u))) :
    Attains J hh K e S f A C d (fun _ _ ↦ 0) := by
  intro z k hk
  refine ⟨fun _ ↦ 0,fun u ↦ AtSize.exact ?_,?_⟩
  · intro v
    exact good z k hk u _ (fun i ↦ ⟨v i,rfl⟩)
  · rw [mean_const ((J z).nonempty (bits z))]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include lim pw src

theorem Attains.empirical_le (ok : Attains J hh K e S f A C d err)
    (z k : Nat) (hk : 1 ≤ k) :
    let t := trials m q B W d
    empirical J hh K e f A C X t z k ≤ t z * err z k := by
  let t := trials m q B W d
  change empirical J hh K e f A C X t z k ≤ _
  obtain ⟨b,stages,hb⟩ := ok z k hk
  refine (Common.Sample.mean_le (g := fun d ↦ (t z : ℝ) * b d) ?_).trans ?_
  · intro d
    have eq := Joint.joint_law k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun u ↦ stage (J z) k d (A z u)) (src z) (fun u ↦ stage_limit k (J z) d (lim z u))
    exact (stages d).penalty_le (Y := Joint.records J hh K e f A X z k d)
      (width_pos bits q pw z) eq
  · rw [mean_scale]
    exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

theorem Attains.precision (ok : Attains J hh K e S f A C d err)
    (pm : PolyBound m) (pq : PolyBound q) (pb : PolyBound B) (pwf : PolyBound W)
    (rare : UniformSmall (magnitude err)) :
    Accuracy (d+2) (fun z k ↦ ENNReal.ofReal
      (empirical J hh K e f A C X (trials m q B W d) z k)) := by
  refine ((rare.mul_poly (trials_poly pm pq pb pwf d)).accuracy _).mono ?_
  intro z k hk
  rw [magnitude,← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((ok.empirical_le lim pw src z k hk).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)))

theorem Attains.accuracy (ok : Attains J hh K e S f A C d err)
    (pm : PolyBound m) (pq : PolyBound q) (pb : PolyBound B) (pwf : PolyBound W)
    (rare : UniformSmall (magnitude err)) :
    Accuracy d (magnitude (loss J hh K e S f A C X pw (trials m q B W d))) := by
  refine (((ok.precision lim pw src pm pq pb pwf rare).add (tail.accuracy _)).add (inverse d)).mono ?_
  intro z k _
  rw [magnitude,abs_of_nonneg (loss_nonneg J hh K e S f A C X pw _ z k)]
  refine (ENNReal.ofReal_le_ofReal (bound (C := C) (J := J) (f := f) (hh := hh)
    (K := K) (e := e) lim pw src d z k)).trans ?_
  exact ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Diagonal

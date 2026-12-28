module

public import Proofs.BeeKEM.Security.PhasePrivateSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open Learning Learning.BatchFit Learning.BatchFit.Prune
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

open FixedCoins (Algorithms)
open Randomize (avg)

variable {ι : Type*} {r : Nat → Nat} {J : Cuts q N}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Nat → Derived.Actors P bits m q} {X : Drawers P m q h w}
    {U : Algorithms ι bits m q N} {C : Plans bits m q N B W} {d : Nat}

def Covered (r : Nat → Nat) (U : Algorithms ι bits m q N) (J : Cuts q N)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ d, ∃ i err, UniformSmall (magnitude (avg (count r) err)) ∧
    ∀ j, Prune.Attains J hh K e S f (A j) (U i d).plan d (err j)

theorem Covered.exact (ok : ∀ d, ∃ i, ∀ j,
    Prune.Attains J hh K e S f (A j) (U i d).plan d (fun _ _ ↦ 0)) :
    Covered r U J hh K e S f A := by
  intro d
  obtain ⟨i,full⟩ := ok d
  refine ⟨i,fun _ _ _ ↦ 0,?_,full⟩
  have zero : avg (count r) (fun _ _ _ ↦ 0) = (fun _ _ ↦ 0) := by
    funext z k
    exact mean_const (positive r z) 0
  rw [zero]
  exact Teach.no_exceptions

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (lim : ∀ j z a, Game.QueryBound (A j z a) (q z+1))
    (pw : ∀ z, 0 < w z) (src : Exact X S)
    (pm : PolyBound m) (pq : PolyBound q)

include lim pw src pm pq

theorem covered_accuracy {err : Nat → Amount}
    (ok : ∀ j, Prune.Attains J hh K e S f (A j) C d (err j))
    (pb : PolyBound B) (pwf : PolyBound W)
    (rare : UniformSmall (magnitude (avg (count r) err))) :
    Accuracy d (magnitude (avg (count r) (fun j ↦
      remainder J hh K e S f (A j) C X pw (trials m q B W d)))) := by
  have small := rare.mul_poly (trials_poly pm pq pb pwf d)
  refine (((small.add tail).accuracy _).add (inverse d)).mono ?_
  intro z k hk
  rw [magnitude,magnitude,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal (mean_abs_le
    (fun j : Fin (count r z) ↦ (remainder_le J hh K e S f (A j.val) C X pw
      (trials m q B W d) z k).trans ((ok j.val).bound (lim j.val) pw src z k hk)))).trans ?_
  rw [Common.Sample.mean_add,Common.Sample.mean_add,mean_const (positive r z),
    mean_const (positive r z),mean_scale]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  exact ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))) le_rfl)

theorem Covered.small {a : Amount} (ok : Covered r U J hh K e S f A)
    (primitive : ∀ i d, Residual.Close a (avg (count r) (fun j ↦
      remainder J hh K e S f (A j) (U i d).plan X pw
        (trials m q (U i d).groups (U i d).width d)))) :
    UniformSmall (magnitude a) := by
  apply UniformSmall.by_approximation
  intro d
  obtain ⟨i,err,small,good⟩ := ok d
  refine ⟨_,_,covered_accuracy lim pw src pm pq good (U i d).few (U i d).small small,
    primitive i d,fun z k _ ↦ ?_⟩
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_comm]
  simpa only [sub_zero] using abs_sub_le (a z k) (avg (count r) (fun j ↦
    remainder J hh K e S f (A j) (U i d).plan X pw
      (trials m q (U i d).groups (U i d).width d)) z k) 0

end Proofs.BeeKEM.Security.Live.Phase.Private

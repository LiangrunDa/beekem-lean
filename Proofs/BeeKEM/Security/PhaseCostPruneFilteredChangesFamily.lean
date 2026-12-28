module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredChanges

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Changes

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Peel.Product

def tables (bits m q N : Nat → Nat) : Tables bits m q N (Rows.dims m q) :=
  fun z _ _ ↦ table (m z) (q z)

def choices (bits m q N : Nat → Nat) : Mixed.Choices bits q N (Rows.dims m q) :=
  fun _ _ _ _ ↦ false

def software (bits m q N : Nat → Nat) : Mixed.Software (Rows.fields bits m q N)
    (tables bits m q N) (choices bits m q N) :=
  fun z k u ↦
    let old := Rows.software bits m q N z k u
    ⟨⟨old.value.field,⟨fun site ↦ ⟨(Pack.Labeling.coor site).isLeft,4⟩,fun _ ↦ rfl⟩,
      old.value.addr,fun _ ↦ ⟨false,1⟩,fun _ ↦ rfl⟩,old.steps+3⟩

theorem ready (bits m q N : Nat → Nat) : Mixed.Ready (software bits m q N) := by
  obtain ⟨p,pp,fee⟩ := Rows.software_ready bits m q N
  refine ⟨_,pp.add (PolyBound.const 4),?_⟩
  intro z k hk u
  obtain ⟨build,run⟩ := fee z k hk u
  exact ⟨Nat.add_le_add build (by decide : 3 ≤ 4),
    fun i xs l v ↦ (run.field i xs l v).trans (Nat.le_add_right _ _),
    fun _ ↦ Nat.le_add_left _ _,fun s ↦ (run.addr s).trans (Nat.le_add_right _ _),
    fun _ ↦ (show 1 ≤ p z+4 by omega)⟩

def rates (m q : Nat → Nat) (r : Nat) := fun z ↦ Sparse.factor (Rows.width (m z) (q z)) r

variable {P : Nat → Suite} {bits m q N h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Scope (r : Nat) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ u, ∀ v ∈ Filtered.pool (q z) k (Joint.outputs J hh K e f A z k u),
    distance (q z) k v ≤ r

noncomputable def misses (r : Nat) : Amount :=
  fun z k ↦ mean fun u : Seeds bits q N z ↦
    (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
      {ω | ¬ Eligible (q z) k {v | distance (q z) k v ≤ r} (Joint.outputs J hh K e f A z k u ω)}

variable {J hh K e S f A} {r : Nat}

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem Scope.of_count
    (bound : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ u,
      ∀ v ∈ Filtered.pool (q z) k (Joint.outputs J hh K e f A z k u),
        (exposed v).card + (issued v).card ≤ r) :
    Scope J hh K e f A r :=
  fun z k hk high u v hit ↦ (distance_le ..).trans (bound z k hk high u v hit)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem Scope.every (ok : Scope J hh K e f A r) :
    Weighted.Every J hh K e f A (Rows.fields bits m q N) (tables bits m q N)
      (Mixed.distributions (choices bits m q N)) (rates m q r) :=
  fun z k hk high u _ h ↦ dense h.2 (ok z k hk high u _ h)

theorem miss_le (r z k : Nat) :
    Weighted.misses J hh K e S f A (Rows.fields bits m q N) (tables bits m q N)
      (Mixed.distributions (choices bits m q N)) (rates m q r) z k ≤
    misses J hh K e S f A r z k := by
  unfold Weighted.misses misses mean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro u _
  refine measureReal_mono ?_
  exact fun ω bad legal ↦ bad fun b win yes ↦ dense yes (legal b win yes)

variable (bits N) (pm : PolyBound m) (pq : PolyBound q)

def base : FixedCoins.Algorithms Nat bits m q N :=
  fun r ↦ Weighted.base (Mixed.catalog (software bits m q N))
    (Mixed.fast (Rows.width_poly pm pq) (ready ..))
    (fun _ ↦ Sparse.factor_pos ..) pm pq
    (Sparse.factor_poly (Rows.width_poly pm pq) r) (PolyBound.const 1) ()

def directory : FixedCoins.Algorithms Nat bits m q N :=
  Filtered.Meter.wrap pm pq (base bits N pm pq)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem sameTraining (r d : Nat) :
    SameTraining ((directory bits N pm pq) r d).plan J P h :=
  Weighted.sameTraining (Mixed.catalog (software bits m q N))
    (Mixed.fast (Rows.width_poly pm pq) (ready ..))
    (fun _ ↦ Sparse.factor_pos ..) pm pq
    (Sparse.factor_poly (Rows.width_poly pm pq) r) (PolyBound.const 1) () d

theorem adequate (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (ok : Scope J hh K e f A r) : Adequate (base bits N pm pq) J hh K e S f A := by
  intro d
  have h := Weighted.of_every (S := S) (Mixed.catalog (software bits m q N))
    (Mixed.fast (Rows.width_poly pm pq) (ready ..))
    (fun _ ↦ Sparse.factor_pos ..) pm pq
    (Sparse.factor_poly (Rows.width_poly pm pq) r) (PolyBound.const 1) lim ok.every d
  obtain ⟨i,err,rare,learn⟩ := h
  exact ⟨r,err,rare,learn⟩

theorem of_rare (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (rare : UniformSmall (magnitude (Cap.amount q (misses J hh K e S f A r)))) :
    Adequate (base bits N pm pq) J hh K e S f A := by
  intro d
  refine ⟨r,_,rare,?_⟩
  intro z k hk
  obtain ⟨b,each,price⟩ := Weighted.attains (J := J) (S := S) (hh := hh) (K := K) (e := e)
    (f := f) lim (Rows.fields bits m q N) (tables bits m q N)
      (Mixed.distributions (choices bits m q N)) (B := rates m q r)
      (fun _ ↦ Sparse.factor_pos ..) d z k hk
  exact ⟨b,each,price.trans (miss_le r z (cap (q z+1) k))⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Changes

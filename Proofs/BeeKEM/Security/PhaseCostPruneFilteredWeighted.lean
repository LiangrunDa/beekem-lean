module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredPeel
public import Proofs.BeeKEM.Security.PhaseCostPrunePeelDensity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Weighted

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Peel.Product (Tables Distributions Dense actions dense_good)

variable {P : Nat → Suite} {bits m q N B W h d s : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (F : Fields bits m q N W) (D : Tables bits m q N d) (w : Distributions bits q N d)
    (B : Nat → Nat)

noncomputable def misses : Amount :=
  fun z k ↦ mean fun u : Seeds bits q N z ↦
    (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
      {ω | ¬ Eligible (q z) k (Peel.Product.pool F D w B z k u)
        (Joint.outputs J hh K e f A z k u ω)}

def Every : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ u,
    pool (q z) k (Joint.outputs J hh K e f A z k u) ⊆ Peel.Product.pool F D w B z k u

theorem supported :
    Rounds.Supported J hh K e S f A F (actions F D w) B (misses J hh K e S f A F D w B) := by
  intro z k _ _
  exact ⟨_,fun u ↦ ⟨Peel.Product.pool F D w B z k u,
    dense_good (w z k u) (D z k u) (fun _ hit ↦ hit),le_rfl⟩,le_rfl⟩

variable {J hh K e S f A F D w B}

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem Every.full (ok : Every J hh K e f A F D w B) :
    Rounds.Full J hh K e f A F (actions F D w) B :=
  fun z k hk upper u ↦ dense_good _ _ fun _ yes ↦ ok z k hk upper u yes

theorem Every.rare (ok : Every J hh K e f A F D w B) :
    UniformSmall (magnitude (Cap.amount q (misses J hh K e S f A F D w B))) := by
  apply (Cap.rare_iff ..).mpr
  refine ⟨_,Negligible.zero,fun z k hk upper ↦ ?_⟩
  have nil (u) : {ω | ¬ Eligible (q z) k (Peel.Product.pool F D w B z k u)
      (Joint.outputs J hh K e f A z k u ω)} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun ω miss ↦ miss (fun b win yes ↦ ok z k hk upper u ⟨⟨win,ω,b,rfl⟩,yes⟩)
  simp only [magnitude,misses,nil,measureReal_empty,mean_const ((J z).nonempty (bits z))]
  simp

theorem attains (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (F : Fields bits m q N W) (D : Tables bits m q N d) (w : Distributions bits q N d)
    (pos : ∀ z, 0 < B z) (r : Nat) :
    Attains J hh K e S f A (Peel.plans (Cap.fields F) (Peel.clipped (actions F D w)) pos r) r
      (Cap.amount q (misses J hh K e S f A F D w B)) :=
  (supported J hh K e S f A F D w B).attains lim pos r

variable (V : Peel.Product.Meter.Catalog F D w s) (fast : Peel.Product.Meter.Fast V)
    (pos : ∀ z, 0 < B z) (pm : PolyBound m) (pq : PolyBound q)
    (pB : PolyBound B) (pW : PolyBound W)

def base : FixedCoins.Algorithms Unit bits m q N :=
  Peel.Product.Meter.directory V fast pos pm pq pB pW

def directory : FixedCoins.Algorithms Unit bits m q N :=
  Meter.wrap pm pq (base V fast pos pm pq pB pW)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem sameTraining (i : Unit) (r : Nat) :
    SameTraining ((directory V fast pos pm pq pB pW) i r).plan J P h :=
  Rounds.sameTraining (Peel.Product.Meter.software V) pos pm pq pB pW
    (Peel.Product.Meter.fast V fast pm pq) i r

theorem adequate (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (rare : UniformSmall (magnitude (Cap.amount q (misses J hh K e S f A F D w B)))) :
    Adequate (base V fast pos pm pq pB pW) J hh K e S f A :=
  fun r ↦ ⟨(),_,rare,attains lim F D w pos r⟩

theorem of_every (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (ok : Every J hh K e f A F D w B) :
    Adequate (base V fast pos pm pq pB pW) J hh K e S f A :=
  adequate V fast pos pm pq pB pW lim ok.rare

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Weighted

module

public import Proofs.BeeKEM.Security.PhaseCostPrunePeelBuckets
public import Proofs.BeeKEM.Security.PhaseCostPrunePeelMain
public import Proofs.BeeKEM.Security.PhaseLearningPrunePeelDensity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Meter

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open Cost (Tick)
open MeasureTheory
open Batch.Path (Sources)
open Residual (magnitude)

variable {P : Nat → Suite} {bits m q N W h B d s : Nat → Nat}
    {F : Fields bits m q N W} {D : Tables bits m q N d} {w : Distributions bits q N d}

abbrev Catalog (F : Fields bits m q N W) (D : Tables bits m q N d)
    (w : Distributions bits q N d) (s : Nat → Nat) :=
  ∀ z k u, Tick (Implementation (F z k u) (D z k u) (w z k u) (s z))

structure Fast (V : Catalog F D w s) : Prop where
  count : PolyBound d
  bits : PolyBound s
  prepare : ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ u,
    (V z k u).steps ≤ p z ∧ (V z k u).value.Within (p z)

variable (V : Catalog F D w s)

def software : Peel.Meter.Software F (actions F D w) :=
  fun z k u ↦ ⟨program (compile (V z k u).value k),(V z k u).steps+3⟩

theorem fast (ok : Fast V) (pm : PolyBound m) (pq : PolyBound q) :
    Peel.Meter.Fast (software V) := by
  obtain ⟨p,pp,ready⟩ := ok.prepare
  intro n pn
  let pay := cost_poly pn ok.count ok.bits (price_poly pm pq pp)
  refine ⟨_,(pp.add (PolyBound.const 3)).add pay,?_⟩
  intro z k hk u
  obtain ⟨build,localCost⟩ := ready z k hk u
  have le := within _ (compile_within _ k localCost) (n z)
  exact ⟨(Nat.add_le_add_right build 3).trans (Nat.le_add_right _ _),
    fun i xs l v ↦ (le.field i xs l v).trans (Nat.le_add_left _ _),
    fun Y len ↦ (le.init Y len).trans (Nat.le_add_left _ _),
    fun Y len a ↦ (le.step Y len a).trans (Nat.le_add_left _ _)⟩

variable (ok : Fast V) (pos : ∀ z, 0 < B z) (pm : PolyBound m) (pq : PolyBound q)
    (pB : PolyBound B) (pW : PolyBound W)

def directory : FixedCoins.Algorithms Unit bits m q N :=
  Peel.Meter.directory (software V) pos pm pq pB pW (fast V ok pm pq)

variable {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

theorem sameTraining (i : Unit) (r : Nat) :
    Oracle.RandomBits.SameTraining ((directory V ok pos pm pq pB pW) i r).plan J P h :=
  Peel.Meter.sameTraining _ pos pm pq pB pW (fast V ok pm pq) i r

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

theorem adequate (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (rare : UniformSmall (magnitude (misses F D w J hh K e f A S B))) :
    FixedCoins.Adequate (directory V ok pos pm pq pB pW) J hh K e S f A :=
  Peel.Meter.adequate _ pos pm pq pB pW (fast V ok pm pq) lim rare
    (Product.supported F D w J hh K e f A S B)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Meter

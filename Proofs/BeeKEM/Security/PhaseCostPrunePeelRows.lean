module

public import Proofs.BeeKEM.Security.PhaseLearningPrunePeelRows
public import Proofs.BeeKEM.Security.PhaseCostPrunePeelMixed
public import Proofs.BeeKEM.Security.PhaseCostTeachCatalog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Rows

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open Cost (Tick)
open Joint.Meter.Color (Lookup)
open MeasureTheory
open Batch.Path (Sources)
open Residual (magnitude)

section One

variable {m q : Nat} {F : Feature m q 1}

def program (V : Feature.Program F) : Mixed.Program F (table m q) (fair m q) where
  field := V
  base := Lookup.const false
  addr := ⟨fun s ↦ ⟨some (index m q (Labeling.coor s)),6⟩,fun _ ↦ rfl⟩
  read i := ⟨fair m q i,6⟩
  value _ := rfl

theorem within {p : Nat} {V : Feature.Program F} (h : V.Within p) :
    (program V).Within (p+7) :=
  ⟨fun i xs l v ↦ (h i xs l v).trans (Nat.le_add_right _ _),
    fun _ ↦ (show 1 ≤ p+7 by omega),fun _ ↦ (show 6 ≤ p+7 by omega),
    fun _ ↦ (show 6 ≤ p+7 by omega)⟩

end One

variable {P : Nat → Suite} {bits m q h N : Nat → Nat}

def dims (m q : Nat → Nat) := fun z ↦ width (m z) (q z)
def fields (bits m q N : Nat → Nat) :=
  Greedy.Meter.fields (Teach.Meter.Catalog.constant m q) bits N

def tables (bits m q N : Nat → Nat) : Tables bits m q N (dims m q) :=
  fun z _ _ ↦ table (m z) (q z)

def choices (bits m q N : Nat → Nat) : Mixed.Choices bits q N (dims m q) :=
  fun z _ _ ↦ fair (m z) (q z)

def software (bits m q N : Nat → Nat) : Mixed.Software (fields bits m q N)
    (tables bits m q N) (choices bits m q N) :=
  fun z k u ↦
    let t := Greedy.Meter.programs (Teach.Meter.Catalog.constant m q) bits N z k u
    ⟨program t.value,t.steps+4⟩

theorem software_ready (bits m q N : Nat → Nat) : Mixed.Ready (software bits m q N) := by
  obtain ⟨p,pp,fee⟩ := Greedy.Meter.catalog_ready (Teach.Meter.Catalog.constant m q)
    bits N (Teach.Meter.Catalog.constant_ready m q)
  refine ⟨_,pp.add (PolyBound.const 7),?_⟩
  intro z k hk u
  obtain ⟨build,fast⟩ := fee z k hk u
  exact ⟨Nat.add_le_add build (by decide : 4 ≤ 7),within fast⟩

def rates (m q : Nat → Nat) (r : Nat) := fun z ↦ factor (m z) (q z) r

variable (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Scope (r : Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ u, ∀ v ∈ Joint.scored k (Joint.outputs J hh K e f A z k u),
    Possible (q z) k v ∧ (needed (q z) v).card ≤ r

variable {J hh K e f A} {r : Nat}

theorem Scope.every (ok : Scope J hh K e f A r) :
    Every (fields bits m q N) (tables bits m q N) (Mixed.distributions (choices bits m q N))
      J hh K e f A (rates m q r) :=
  fun z k hk u _ hit ↦ dense (ok z k hk u _ hit).1 (ok z k hk u _ hit).2

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem Scope.rare (ok : Scope J hh K e f A r) (S : ∀ z, Sources (P z) Unit) :
    UniformSmall (magnitude (misses (fields bits m q N) (tables bits m q N)
      (Mixed.distributions (choices bits m q N)) J hh K e f A S (rates m q r))) :=
  Every.rare _ _ _ _ _ _ _ _ _ S ok.every

def directory (bits N : Nat → Nat) (M : Nat) (pq : PolyBound q) (r : Nat) :=
  Product.Meter.directory (Mixed.catalog (software bits (fun _ ↦ M) q N))
    (Mixed.fast (width_poly (PolyBound.const M) pq) (software_ready ..))
    (fun z ↦ positive M (q z) r) (PolyBound.const M) pq (factor_poly M pq r)
    (PolyBound.const 1)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Rows

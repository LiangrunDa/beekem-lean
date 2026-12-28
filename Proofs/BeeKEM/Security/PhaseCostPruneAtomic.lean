module

public import Proofs.BeeKEM.Security.PhaseCostPruneExact
public import Proofs.BeeKEM.Security.OracleAtomicIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.FixedCoins

open BatchFit.Meter (Codes Fast)
open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Learning.Meter (Primitive)
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Residual (Amount magnitude)

open Oracle

structure Algorithm (bits m q N : Nat → Nat) where
  groups : Nat → Nat
  width : Nat → Nat
  plan : BatchFit.Plans bits m q N groups width
  run : Codes plan
  few : PolyBound groups
  small : PolyBound width
  fast : Fast run

variable {ι : Type*} {P : Nat → Suite} {σ : Nat → Type} {bits m q h N W : Nat → Nat}
    {J : Cuts q N} [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {hh : ∀ z, 0 < h z}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {T : Primitive P} {D : Schedules J}

abbrev Algorithms (ι : Type*) (bits m q N : Nat → Nat) :=
  ι → Nat → Algorithm bits m q N

variable (U : Algorithms ι bits m q N)

section Directory

variable (D : Schedules J) (T : Primitive P)
    (S : ∀ z, Sources (P z) Unit) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (h : Nat → Nat)

def raw (Z : RawPolicy P bits m σ) (a : ι × Nat) : Atomic.Original.Entry P bits :=
  Atomic.Original.entry (Randomize.Meter.RawCert
    (Meter.Raw D (U a.1 a.2).run T S e h Z a.2) Z false) Z.unit

def flex (Z : FlexPolicy P bits m q σ) (enc : ∀ z, (P z).DK → Bits (bits z))
    (a : ι × Nat) : Atomic.Tagged.Entry P bits :=
  Atomic.Tagged.entry (Randomize.Meter.FlexCert
    (Meter.Flex D (U a.1 a.2).run T S e h Z enc a.2) Z e false) Z.unit

end Directory

def Adequate (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) : Prop :=
  ∀ d, ∃ i err, UniformSmall (magnitude err) ∧
    Attains J hh K e S f A (U i d).plan d err

def exactEnd {F : Fields bits m q N W} (V : Programs F) (pm : PolyBound m) (pq : PolyBound q)
    (pW : PolyBound W) (ready : Greedy.Meter.Ready V) : Algorithms Nat bits m q N :=
  fun r d ↦ ⟨_,W,Exact.plans F r d,Exact.Meter.codes V r d,
    Many.Exact.groups_poly pm pq pW r d,pW,Exact.Meter.fast V pm pq pW ready r d⟩

theorem of_supported {F : Fields bits m q N W} (V : Programs F) (pm : PolyBound m)
    (pq : PolyBound q) (pW : PolyBound W) (ready : Greedy.Meter.Ready V)
    {r : Nat} {err : Amount}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} (rare : UniformSmall (magnitude err))
    (ok : Supported J hh K e S f A F (fun _ ↦ r+2) err) :
    Adequate (exactEnd V pm pq pW ready) J hh K e S f A :=
  fun d ↦ ⟨r,err,rare,Exact.attains ok d⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.FixedCoins

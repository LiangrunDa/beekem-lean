module

public import Proofs.BeeKEM.Security.PhaseTrafficClockNameBatchMeter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Batch

open Learning.Joint (outputs)
open Filtered.Selective (Tiny)
open Phase.Auto (Cuts)
open Oracle.RandomBits (SameTraining)

variable {P : Nat → Suite} {bits m q N h : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

open MeasureTheory
open Lottery.Retry (mean_const)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

variable {F : Flags m q}

def PublicBatches (F : Flags m q) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) :=
  Session hh K e S f A (fun z k ↦ Delivered (F z k))

theorem almost (ok : Session hh K e S f A (fun z k ↦ Aligned (F z k))) :
    Names.Almost (fields F) hh K e S f A 0 := by
  intro z k lo hi
  refine ⟨fun _ ↦ chart (m z) (q z),(ok z k lo hi).mono ?_⟩
  intro x good y D win i touch wallet
  have history := Truth.derived D (f z) (A z (Derived.tags x)) k (fun _ ↦ false) (x,y)
  exact (good y win).certified (r := 0) history win i touch wallet

theorem PublicBatches.almost (ok : PublicBatches F hh K e S f A) :
    Names.Almost (fields F) hh K e S f A 0 := by
  apply Batch.almost
  intro z k lo hi
  refine (ok z k lo hi).mono ?_
  intro x good y D t win
  exact (good y win).aligned (Truth.derived D (f z) (A z (Derived.tags x)) k (fun _ ↦ false) (x,y))

theorem adequate (pm : PolyBound m) (pq : PolyBound q)
    (V : Codes F) (speed : Fast V) (plain : Steady F)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1)) (tiny : ∀ z, Tiny (J z))
    (ok : PublicBatches F hh K e S f A) :
    Filtered.Adequate (Names.base bits N pm pq (codes V) (fast pm pq speed)) J hh K e S f A :=
  Names.adequate pm pq _ _ (steady plain) lim tiny ok.almost

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem sameTraining (bits N : Nat → Nat) {J : Cuts q N} (pm : PolyBound m) (pq : PolyBound q)
    (V : Codes F) (speed : Fast V) (i d : Nat) :
    SameTraining (Names.directory bits N pm pq (codes V) (fast pm pq speed) i d).plan J P h :=
  Names.sameTraining bits N pm pq _ _ i d

end Batch

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names

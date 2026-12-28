module

public import Proofs.BeeKEM.Security.PhaseTrafficScanCount
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredShard

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Online Serial throughRow)
open Pack.Labeling (Site Limits Palette permitted_initial permitted_row)
open Learning.BatchFit.Prune
open Learning.Joint.Meter.Color (Lookup Program)
open Pack.Meter (Routine)
open Cost (Tick ViewBound)

namespace Intervals
open Timing
open Frontier (users)
open Bands.Mirror (minimum)
open Oracle.RandomBits (SameTraining)
open Learning.Joint (outputs)
open Phase.Auto (Cuts)

section One

variable {m q k r : Nat} {v : Transcript (User m)}

def Remaining (r q k : Nat) (v : Transcript (User m)) :=
  r < (users v.log).card + (Count.issues v.log).card / (k+1) →
    minimum q k (Common.all m) v ≤ r

theorem automatic (small : (users v.log).card + (Count.issues v.log).card / (k+1) ≤ r) :
    Remaining r q k v := fun bad ↦ (small.not_gt bad).elim

theorem ratio (limit : v.log.length ≤ q+1)
    (small : (users v.log).card + (q+1) / (k+1) ≤ r) :
    Remaining r q k v :=
  automatic <| (Nat.add_le_add_left
    (Nat.div_le_div_right (Count.issues_bound.trans limit)) _).trans small

theorem test (log : RealLog v.dag v.log) (yes : Filtered.possible q k v = true)
    (small : Remaining r q k v) : Bands.Mirror.Test r q k v := by
  refine ⟨yes,?_⟩
  rcases le_or_gt ((users v.log).card + (Count.issues v.log).card / (k+1)) r with le | gt
  · exact (Count.minimum_issues log yes).trans le
  exact small gt

end One

variable {P : Nat → Suite} {bits m q N h : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

def Small (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (r : Nat) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ u, ∀ v ∈ Filtered.pool (q z) k (outputs J hh K e f A z k u),
    Remaining r (q z) k v

theorem full {r : Nat} (small : Small J hh K e f A r) :
    Filtered.Classes.Full J hh K e f A ((tables m q r).rules bits N) 0 := by
  intro z k hk upper u
  apply buckets
  intro v mem
  have guard := small z k hk upper u v mem
  obtain ⟨⟨_,ω,b,rfl⟩,yes⟩ := mem
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let L := stage (J z) k u (A z (Derived.tags ω.1))
  exact tested (test (real_log_derived D k ω (fun _ ↦ b) L (f z)) yes guard)
    (Pack.serial_derived D (f z) L k (fun _ ↦ b) ω)

variable (bits N) (pm : PolyBound m) (pq : PolyBound q) (r : Nat)

def base : FixedCoins.Algorithms Nat bits m q N :=
  Filtered.Classes.base ((tables m q r).programs bits N) pm pq (Bands.Mirror.total_poly pm pq r)
    (pm.add (PolyBound.const 2))
    ((tables m q r).ready bits N pm pq (Bands.Mirror.total_poly pm pq r) (fast r pq))

def directory : FixedCoins.Algorithms Nat bits m q N :=
  Filtered.Meter.wrap pm pq (base bits N pm pq r)

theorem sameTraining (i d : Nat) :
    SameTraining (directory bits N pm pq r i d).plan J P h :=
  Filtered.Classes.sameTraining ((tables m q r).programs bits N) pm pq (Bands.Mirror.total_poly pm pq r)
    (pm.add (PolyBound.const 2))
    ((tables m q r).ready bits N pm pq (Bands.Mirror.total_poly pm pq r) (fast r pq)) i d

variable {bits N}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

theorem adequate (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (small : Small J hh K e f A r) :
    Filtered.Adequate (base bits N pm pq r) J hh K e S f A :=
  Filtered.Classes.of_full ((tables m q r).programs bits N) pm pq (Bands.Mirror.total_poly pm pq r)
    (pm.add (PolyBound.const 2))
    ((tables m q r).ready bits N pm pq (Bands.Mirror.total_poly pm pq r) (fast r pq)) lim (full small)

end Intervals

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows

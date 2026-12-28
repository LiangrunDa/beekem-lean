module

public import Proofs.BeeKEM.Security.PhasePrivateRegistryRisk

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Registry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Learning.BatchFit.Prune.Sampling (Setup)
open Live.Monitor (Policy)

variable {P : Nat → Suite} {bits m q h r L W : Nat → Nat} {σ τ : Nat → Type}

open Traffic.ScanRows.Audit (Good clipped clip_fast probe)
open Agreement.Observe (protect)
open Agreement.Observe.Windows (margin)
open Learning.BatchFit.Prune
open Filtered.Direct (schedule cuts)

open Residual (Amount magnitude Close)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (H : Traffic.ScanRows.Family m q L W) (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

local notation "F" => guard P bits H

variable (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L) (pW : PolyBound W)
    (fast : H.Fast)
local notation "catalog" => (Traffic.ScanRows.Family.directory (bits := bits) pm pq
  (clipped H) pL pW (clip_fast H fast))
local notation "lists" => (Traffic.ScanRows.Family.programs (clipped H) bits (fun _ ↦ 1))
local notation "fee" => (Traffic.ScanRows.Family.ready (clipped H) _ _ pm pq pL (clip_fast H fast))

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem training (j d : Nat) :
    Oracle.RandomBits.SameTraining (catalog j d).plan (cuts q) P h :=
  Shard.Unary.sameTraining lists pm pq pL pW fee j d

theorem raw_covered (b : Bool) : Covered r catalog (cuts q) hh S.K S.e S.S
    (fun _ ↦ Data.unchanged) (fun i z _ ↦ rawPlayer q (rawGuard F A q b) i z) :=
  shards lists pm pq pL pW fee
    (fun i z _ ↦ Actor.originals_limit q (fix (rawGuard F A q b) i) z)
    (fun i ↦ Traffic.ScanRows.Family.full (raw_runs H S hh A b i))

theorem flex_covered (b : Bool) : Covered r catalog (cuts q) hh S.K S.e S.S
    (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer (flexGuard F T b)) :=
  shards lists pm pq pL pW fee
    (fun i ↦ Actor.tagged_limit (fix (flexGuard F T b) i))
    (fun i ↦ Traffic.ScanRows.Family.full (flex_runs H S hh T b i))

end Proofs.BeeKEM.Security.Live.Phase.Private.Registry

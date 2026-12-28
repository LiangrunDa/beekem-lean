module

public import Proofs.BeeKEM.Security.PhaseTrafficScanAuditProgram
public import Proofs.BeeKEM.Security.PhasePrivateGuarded
public import Proofs.BeeKEM.Security.PhasePrivateShard
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredDirect
public import Proofs.BeeKEM.Security.PhaseTrafficScanMain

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

variable (P bits) (H : Traffic.ScanRows.Family m q L W)

def guard : Policies P bits m (fun z ↦ Agreement.Observe.State (User (m z))) :=
  fun z ↦ protect (probe H z)

theorem affordable (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L) (fast : H.Fast) :
    Affordable q (guard P bits H) := by
  obtain ⟨f,pf,bound⟩ := Traffic.ScanRows.Audit.fast H pm pq pL fast
  exact ⟨f,pf,fun z ↦ bound z _⟩

variable {P bits} (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

local notation "F" => guard P bits H

theorem raw_runs (b : Bool) (i : Nat) :
    (clipped H).Runs hh S.K S.e (fun _ ↦ Data.unchanged)
      (fun z _ ↦ rawPlayer q (rawGuard F A q b) i z) := by
  intro z k pos d x y D t acc
  have eq : rawPlayer q (rawGuard F A q b) i z = (F z).apply b (rawPlayer q A i z) :=
    (F z).realizes b (fix A i z) _
  dsimp only [t] at acc ⊢
  rw [eq] at acc ⊢
  exact Traffic.ScanRows.Audit.covered H z D _ k _ _ _ b (Actor.originals_limit q (fix A i) z) pos acc.1

theorem flex_runs (b : Bool) (i : Nat) :
    (clipped H).Runs hh S.K S.e
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer (flexGuard F T b) i) := by
  intro z k pos d x y D t acc
  have eq : flexPlayer (flexGuard F T b) i z (Derived.tags x) =
      (F z).apply b (flexPlayer T i z (Derived.tags x)) :=
    (F z).realizes b ((fix T i z) (Derived.tags x)).value _
  dsimp only [t] at acc ⊢
  rw [eq] at acc ⊢
  exact Traffic.ScanRows.Audit.covered H z D _ k _ _ _ b (Actor.tagged_limit (fix T i) z (Derived.tags x)) pos acc.1

end Proofs.BeeKEM.Security.Live.Phase.Private.Registry

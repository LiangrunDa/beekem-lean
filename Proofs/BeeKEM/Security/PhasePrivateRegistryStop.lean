module

public import Proofs.BeeKEM.Security.PhasePrivateRegistry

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

variable (H : Traffic.ScanRows.Family m q L W) (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

local notation "F" => guard P bits H

theorem outside_of_stop {a : Nat} {ok : Prop} (t : Transcript (User a))
    (v : Bool → Transcript (User a)) (stop : Live.Monitor.Outcome t v)
    (exactly : v true = t ↔ ok) : (v true).log.length < t.log.length ↔ ¬ok := by
  rw [← exactly]
  rcases stop with same | ⟨_,len,_⟩
  · simp [same]
  · exact iff_of_true len fun eq ↦ (lt_irrefl _) (eq ▸ len)

theorem raw_stopped (z k : Nat) (x : Sample P bits m q h r z) (b : Bool) :
    let G := rawGame S hh m q r z
    let t := G.run (rawActor A q z) k (fun _ ↦ b) x
    (G.run (rawActor (rawGuard F A q true) q z) k (fun _ ↦ b) x).log.length < t.log.length ↔
      ¬Good H z t.log := by
  refine outside_of_stop _ _ (rawStops F A S hh q z k b x) ?_
  simp only [rawGame,rawActor,run,rawActor_guard]
  have eq := Traffic.ScanRows.Audit.unchanged H z (protocol S hh m q z) Data.unchanged k
    x.2 (fun _ ↦ b) ((read A z x.1).value.player (q z+1)) true
  rw [Data.original] at eq
  exact eq

theorem flex_stopped (z k : Nat) (x : Sample P bits m q h r z) (b : Bool) :
    let G := flexGame S hh m q r z
    let t := G.run (flexActor T z) k (fun _ ↦ b) x
    (G.run (flexActor (flexGuard F T true) z) k (fun _ ↦ b) x).log.length < t.log.length ↔
      ¬Good H z t.log := by
  refine outside_of_stop _ _ (flexStops F T S hh z k b x) ?_
  simp only [flexGame,flexActor,run,Source.compiled_run,flexActor_guard]
  exact Traffic.ScanRows.Audit.unchanged H z _ _ _ _ _ _ _

theorem raw_early_iff (z k : Nat) (x : Sample P bits m q h r z) (b : Bool) :
    let G := rawGame S hh m q r z
    let t := G.run (rawActor A q z) k (fun _ ↦ b) x
    Live.Monitor.Early k t (G.run (rawActor (rawGuard F A q true) q z) k (fun _ ↦ b) x) ↔
      ¬Good H z (margin k t.log) := by
  simp only [rawGame,rawActor,run,rawActor_guard]
  have eq := Traffic.ScanRows.Audit.early H z (protocol S hh m q z) Data.unchanged k
    x.2 (fun _ ↦ b) ((read A z x.1).value.player (q z+1)) true
  rw [Data.original] at eq
  exact eq

theorem flex_early_iff (z k : Nat) (x : Sample P bits m q h r z) (b : Bool) :
    let G := flexGame S hh m q r z
    let t := G.run (flexActor T z) k (fun _ ↦ b) x
    Live.Monitor.Early k t (G.run (flexActor (flexGuard F T true) z) k (fun _ ↦ b) x) ↔
      ¬Good H z (margin k t.log) := by
  simp only [flexGame,flexActor,run,Source.compiled_run,flexActor_guard]
  exact Traffic.ScanRows.Audit.early H z _ _ _ _ _ _ _

end Proofs.BeeKEM.Security.Live.Phase.Private.Registry

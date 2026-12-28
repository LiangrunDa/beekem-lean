module

public import Proofs.BeeKEM.Security.PhaseTrafficPrefixAudit
public import Proofs.BeeKEM.Security.PhasePrivateGuarded
public import Proofs.BeeKEM.Security.PhasePrivateShard
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredDirect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Learning.BatchFit.Prune.Sampling (Setup)
open Live.Monitor (Policy)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ τ : Nat → Type}

open Traffic.LongWindow.Sparse (audit audit_steps audit_poly audit_nil audit_iff untouched)
open Agreement.Observe (protect protect_poly protect_within protect_run)
open Traffic.LongWindow (Clear)
open Traffic.Frontier (users)
open Learning.BatchFit.Prune
open Filtered.Direct (schedule cuts)

variable (P bits m q) (l : Nat)

def restrictUsers :
    Policies P bits m (fun z ↦ Agreement.Observe.State (User (m z))) :=
  fun z ↦ protect (audit (q z) l)

variable {m q}

theorem affordable (pm : PolyBound m) (pq : PolyBound q) :
    Affordable q (restrictUsers P bits m q l) :=
  ⟨_,protect_poly (pq.add (PolyBound.const 1)) (audit_poly pm pq),
    fun z ↦ protect_within _ (audit_steps (q z) l)⟩

variable {P bits} (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

local notation "F" => restrictUsers P bits m q l

def Outside {a : Nat} (q l : Nat) (t : Transcript (User a)) : Prop :=
  ¬ (Clear q t ∧ (users t.log).card ≤ l)

theorem outside_iff {a q l : Nat} (t : Transcript (User a)) :
    Outside q l t ↔ (audit q l t.dag t.log).value ≠ true :=
  not_congr (audit_iff q l t).symm

theorem outside_of_stop {a q l : Nat} (t : Transcript (User a)) (v : Bool → Transcript (User a))
    (stop : Live.Monitor.Outcome t v)
    (exactly : v true = t ↔ (audit q l t.dag t.log).value = true) :
    (v true).log.length < t.log.length ↔ Outside q l t := by
  rw [outside_iff,Ne,← exactly]
  rcases stop with same | ⟨_,len,_⟩
  · simp [same]
  · exact iff_of_true len fun eq ↦ (lt_irrefl _) (eq ▸ len)

theorem raw_stopped (z k : Nat) (x : Sample P bits m q h r z) (b : Bool) :
    let G := rawGame S hh m q r z
    let t := G.run (rawActor A q z) k (fun _ ↦ b) x
    (G.run (rawActor (rawGuard F A q true) q z) k (fun _ ↦ b) x).log.length < t.log.length ↔
      Outside (q z) l t := by
  refine outside_of_stop _ _ (rawStops F A S hh q z k b x) ?_
  simp only [rawGame,rawActor,run,rawActor_guard]
  have eq := untouched (q := q z) (r := l) (protocol S hh m q z) Data.unchanged k
    x.2 (fun _ ↦ b) ((read A z x.1).value.player (q z+1)) true
  rw [Data.original] at eq
  exact eq

theorem flex_stopped (z k : Nat) (x : Sample P bits m q h r z) (b : Bool) :
    let G := flexGame S hh m q r z
    let t := G.run (flexActor T z) k (fun _ ↦ b) x
    (G.run (flexActor (flexGuard F T true) z) k (fun _ ↦ b) x).log.length < t.log.length ↔
      Outside (q z) l t := by
  refine outside_of_stop _ _ (flexStops F T S hh z k b x) ?_
  simp only [flexGame,flexActor,run,Source.compiled_run,flexActor_guard]
  exact untouched (q := q z) (r := l) _ _ _ _ _ _ _

theorem raw_runs (b : Bool) (i : Nat) :
    Traffic.LongWindow.Sparse.Runs (q := q) l hh S.K S.e (fun _ ↦ Data.unchanged)
      (fun z _ ↦ rawPlayer q (rawGuard F A q b) i z) := by
  intro z k _ d x y D t _
  have eq : rawPlayer q (rawGuard F A q b) i z = (F z).apply b (rawPlayer q A i z) :=
    (F z).realizes b (fix A i z) _
  apply (audit_iff (q z) l t).mp
  dsimp only [t]
  rw [eq]
  exact protect_run D _ _ _ _ _ _ _ (audit_nil _ _ _)

theorem flex_runs (b : Bool) (i : Nat) :
    Traffic.LongWindow.Sparse.Runs l hh S.K S.e
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer (flexGuard F T b) i) := by
  intro z k _ d x y D t _
  have eq : flexPlayer (flexGuard F T b) i z (Derived.tags x) =
      (F z).apply b (flexPlayer T i z (Derived.tags x)) :=
    (F z).realizes b ((fix T i z) (Derived.tags x)).value _
  apply (audit_iff (q z) l t).mp
  dsimp only [t]
  rw [eq]
  exact protect_run D _ _ _ _ _ _ _ (audit_nil _ _ _)

end Proofs.BeeKEM.Security.Live.Phase.Private

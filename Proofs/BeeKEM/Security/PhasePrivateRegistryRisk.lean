module

public import Proofs.BeeKEM.Security.PhasePrivateRegistryStop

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

section

variable (z : Nat) {Ω : Type} [MeasurableSpace Ω] {Y R : Type}

def refused (G : Game (User (m z)) Ω Y R) (A : Game.Player (User (m z)) R)
    (k : Nat) (b : Bool) : Set Ω :=
  {x | ¬Good H z (G.run A k (fun _ ↦ b) x).log}

noncomputable def missed (G : Game (User (m z)) Ω Y R) (μ : Measure Ω)
    (A : Game.Player (User (m z)) R) (k : Nat) : ℝ :=
  μ.real {x | x ∈ refused H z G A k true ∧ G.Scored A k true x} -
  μ.real {x | x ∈ refused H z G A k false ∧ G.Scored A k false x}

theorem missed_eq (G : Game (User (m z)) Ω Y R) (μ : Measure Ω)
    (A : Game.Player (User (m z)) R) (B : Bool → Game.Player (User (m z)) R) (k : Nat)
    (hit : ∀ x b, (G.run (B true) k (fun _ ↦ b) x).log.length <
      (G.run A k (fun _ ↦ b) x).log.length ↔ ¬Good H z (G.run A k (fun _ ↦ b) x).log) :
    Live.Monitor.residual G μ A B k = missed H z G μ A k := by
  have same (b : Bool) : Live.Monitor.continued G A B k b =
      {x | x ∈ refused H z G A k b ∧ G.Scored A k b x} := by
    ext x
    exact and_congr (hit x b) Iff.rfl
  rw [Live.Monitor.residual,missed,same,same]

end

noncomputable def rawFailure (z k : Nat) : ℝ≥0∞ :=
  distribution S m q h r z ({x | ¬ Good H z (margin k ((rawGame S hh m q r z).run (rawActor A q z) k (fun _ ↦ false) x).log)})

noncomputable def rawMissed : Amount :=
  fun z k ↦ missed H z (rawGame S hh m q r z) (distribution S m q h r z)
    (rawActor A q z) k

theorem raw_failure : rawEarly F S hh A q = rawFailure H S hh A := by
  funext z k
  unfold rawEarly rawFailure
  congr 1
  ext x
  exact raw_early_iff H S hh A z k x false

theorem raw_missed :
    rawContinuation F S hh A q = rawMissed H S hh A := by
  funext z k
  exact missed_eq H z (rawGame S hh m q r z) (distribution S m q h r z)
    (rawActor A q z) (fun b ↦ rawActor (rawGuard F A q b) q z) k
    (raw_stopped H S hh A z k)

noncomputable def flexFailure (z k : Nat) : ℝ≥0∞ :=
  distribution S m q h r z ({x | ¬ Good H z (margin k ((flexGame S hh m q r z).run (flexActor T z) k (fun _ ↦ false) x).log)})

noncomputable def flexMissed : Amount :=
  fun z k ↦ missed H z (flexGame S hh m q r z) (distribution S m q h r z)
    (flexActor T z) k

theorem flex_failure : flexEarly F S hh T = flexFailure H S hh T := by
  funext z k
  unfold flexEarly flexFailure
  congr 1
  ext x
  exact flex_early_iff H S hh T z k x false

theorem flex_missed :
    flexContinuation F S hh T = flexMissed H S hh T := by
  funext z k
  exact missed_eq H z (flexGame S hh m q r z) (distribution S m q h r z)
    (flexActor T z) (fun b ↦ flexActor (flexGuard F T b) z) k
    (flex_stopped H S hh T z k)

end Proofs.BeeKEM.Security.Live.Phase.Private.Registry

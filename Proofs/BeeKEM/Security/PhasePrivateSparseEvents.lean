module

public import Proofs.BeeKEM.Security.PhasePrivateSparse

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

open Residual (Amount magnitude Close)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (l : Nat)
    (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Learning.BatchFit.Prune
open Traffic.LongWindow.Sparse (grouped programs ready size_poly)
open Filtered.Direct (schedule cuts)

local notation "F" => restrictUsers P bits m q l

section

variable {a : Nat} {Ω : Type} [MeasurableSpace Ω] {Y R : Type}

def refused (q l : Nat) (G : Game (User a) Ω Y R) (A : Game.Player (User a) R)
    (k : Nat) (b : Bool) : Set Ω :=
  {x | Outside q l (G.run A k (fun _ ↦ b) x)}

noncomputable def missed (q l : Nat) (G : Game (User a) Ω Y R) (μ : Measure Ω)
    (A : Game.Player (User a) R) (k : Nat) : ℝ :=
  μ.real {x | x ∈ refused q l G A k true ∧ G.Scored A k true x} -
  μ.real {x | x ∈ refused q l G A k false ∧ G.Scored A k false x}

theorem missed_eq {q l : Nat} (G : Game (User a) Ω Y R) (μ : Measure Ω)
    (A : Game.Player (User a) R) (B : Bool → Game.Player (User a) R) (k : Nat)
    (hit : ∀ x b, (G.run (B true) k (fun _ ↦ b) x).log.length <
      (G.run A k (fun _ ↦ b) x).log.length ↔ Outside q l (G.run A k (fun _ ↦ b) x)) :
    Live.Monitor.residual G μ A B k = missed q l G μ A k := by
  have same (b : Bool) : Live.Monitor.continued G A B k b =
      {x | x ∈ refused q l G A k b ∧ G.Scored A k b x} := by
    ext x
    exact and_congr (hit x b) Iff.rfl
  rw [Live.Monitor.residual,missed,same,same]

end

noncomputable def rawFailure (q : Nat → Nat) (z k : Nat) : ℝ≥0∞ :=
  distribution S m q h r z (refused (q z) l (rawGame S hh m q r z)
    (rawActor A q z) k false)

noncomputable def rawMissed (q : Nat → Nat) : Amount :=
  fun z k ↦ missed (q z) l (rawGame S hh m q r z) (distribution S m q h r z)
    (rawActor A q z) k

theorem raw_failure (rare : UniformSmall (rawFailure l S hh A q)) :
    UniformSmall (rawEarly F S hh A q) := by
  refine rare.mono fun z k _ ↦ measure_mono ?_
  exact fun x hit ↦ (raw_stopped l S hh A z k x false).mp hit.1

theorem raw_missed :
    rawContinuation F S hh A q = rawMissed l S hh A q := by
  funext z k
  exact missed_eq (q := q z) (l := l) (rawGame S hh m q r z) (distribution S m q h r z)
    (rawActor A q z) (fun b ↦ rawActor (rawGuard F A q b) q z) k
    (raw_stopped (q := q) l S hh A z k)

noncomputable def flexFailure (z k : Nat) : ℝ≥0∞ :=
  distribution S m q h r z (refused (q z) l (flexGame S hh m q r z)
    (flexActor T z) k false)

noncomputable def flexMissed : Amount :=
  fun z k ↦ missed (q z) l (flexGame S hh m q r z) (distribution S m q h r z)
    (flexActor T z) k

theorem flex_failure (rare : UniformSmall (flexFailure l S hh T)) :
    UniformSmall (flexEarly F S hh T) := by
  refine rare.mono fun z k _ ↦ measure_mono ?_
  exact fun x hit ↦ (flex_stopped l S hh T z k x false).mp hit.1

theorem flex_missed :
    flexContinuation F S hh T = flexMissed l S hh T := by
  funext z k
  exact missed_eq (q := q z) (l := l) (flexGame S hh m q r z) (distribution S m q h r z)
    (flexActor T z) (fun b ↦ flexActor (flexGuard F T b) z) k
    (flex_stopped l S hh T z k)

variable (pm : PolyBound m) (pq : PolyBound q)
local notation "catalog" => grouped bits l pm pq
local notation "lists" => (programs bits m q (fun _ ↦ 1) l)
local notation "size" => (size_poly pm pq l)
local notation "width" => (pm.add (PolyBound.const 2))
local notation "fee" => (ready _ _ _ _ l pm pq)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem sparse_training (j d : Nat) :
    Oracle.RandomBits.SameTraining (catalog j d).plan (cuts q) P h :=
  Shard.Unary.sameTraining lists pm pq size width fee j d

theorem raw_sparse_covered (b : Bool) : Covered r catalog (cuts q) hh S.K S.e S.S
    (fun _ ↦ Data.unchanged) (fun i z _ ↦ rawPlayer q (rawGuard F A q b) i z) :=
  shards lists pm pq size width fee
    (fun i z _ ↦ Actor.originals_limit q (fix (rawGuard F A q b) i) z)
    (fun i ↦ (raw_runs l S hh A b i).full)

theorem flex_sparse_covered (b : Bool) : Covered r catalog (cuts q) hh S.K S.e S.S
    (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer (flexGuard F T b)) :=
  shards lists pm pq size width fee
    (fun i ↦ Actor.tagged_limit (fix (flexGuard F T b) i))
    (fun i ↦ (flex_runs l S hh T b i).full)

end Proofs.BeeKEM.Security.Live.Phase.Private

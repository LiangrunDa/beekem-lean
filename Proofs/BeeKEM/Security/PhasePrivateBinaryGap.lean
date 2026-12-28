module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

open scoped ENNReal
open Residual (Amount Lower deficit)
open Window (UpTo)
open Lottery.Retry (mean)

section

variable {U Ω Y R : Type} [MeasurableSpace Ω] {X : Nat → Type}
    (G : Game U Ω Y R) (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def score (A : Game.Player U R) (k : Nat) :=
  diff fun v ↦ G.outputProb μ A k true (fun _ ↦ v)

theorem vote_score (b : Bool) (A B : Game.Player U R) (k : Nat)
    (meas : ∀ v, MeasurableSet {x | Game.Accept k true (G.run A k (fun _ ↦ v) x)})
    (eq : ∀ x w, Game.Accept k true (G.run B k w x) ↔
      if b then Game.Accept k true (G.run A k w x) else ¬Game.Accept k true (G.run A k w x)) :
    score G μ B k = if b then score G μ A k else -score G μ A k := by
  cases b with
  | false =>
    have neg (v : Bool) : G.outputProb μ B k true (fun _ ↦ v) =
        1 - G.outputProb μ A k true (fun _ ↦ v) := by
      rw [Game.outputProb,Game.outputProb,← probReal_compl_eq_one_sub (meas v)]
      exact congrArg μ.real (Set.ext fun x ↦ (eq x _).trans (by simp))
    simp only [score,diff,neg,Bool.false_eq_true,↓reduceIte]
    ring
  | true =>
    have same (v : Bool) : G.outputProb μ B k true (fun _ ↦ v) =
        G.outputProb μ A k true (fun _ ↦ v) :=
      congrArg μ.real (Set.ext fun x ↦ (eq x _).trans (by simp))
    simp only [score,same,↓reduceIte]

theorem average_score (A : DrawCode r X) (z : Nat) (play : X z → Game.Player U R)
    (k : Nat) (obs : Observable G z play k) :
    score (game G (r z)) ((uniform (r z)).prod μ) (actor A z play) k =
      mean fun i : Fin (count r z) ↦ score G μ (play (fix A i.val z)) k := by
  let E := fun b a ↦ {ω | Game.Accept k true (G.run (play a) k (fun _ ↦ b) ω)}
  simp only [score,Game.outputProb,run]
  exact signed μ A z E (fun b a ↦ obs a b)

end

variable (S : Setup P bits) (hh : ∀ z, 0 < h z) (b : Bool)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def rawAmount (q : Nat → Nat) : Amount :=
  fun z k ↦ totalRaw m q h hh S (raw b q A (clipped q z k)) z k

noncomputable def flexAmount : Amount :=
  fun z k ↦ totalFlex hh S (flex b T (clipped q z k)) z k

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_score (q : Nat → Nat) (z k : Nat) :
    score (rawGame S hh m q r z) (distribution S m q h r z) (rawActor A q z) k =
      totalRaw m q h hh S A z k := by
  let D := (protocol S hh m q z).controller.source
  let μ := law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))
  exact average_score D.game μ A z (fun a ↦ a.player (q z+1)) k
    (fun _ _ ↦ D.measurable_accept _ _ _ _)

theorem flex_score (z k : Nat) :
    score (flexGame S hh m q r z) (distribution S m q h r z) (flexActor T z) k =
      totalFlex hh S T z k := by
  let D := ((protocol S hh m q z).derived (Derived.transform (S.enc z) (S.decode z))).tagged
    Derived.tags
  let μ := law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))
  have eq := average_score D.game μ T z (fun a ↦ Tag.compile (Actor.select a)) k
    (fun _ _ ↦ D.measurable_accept _ _ _ _)
  refine eq.trans ?_
  simp only [D,score,Game.outputProb,Source.compiled_run]
  rfl

theorem raw_gap (q : Nat → Nat) (z k : Nat) :
    rawAmount S hh b A q z k =
      if b then totalRaw m q h hh S A z k else -totalRaw m q h hh S A z k := by
  let D := (protocol S hh m q z).controller.source
  rw [rawAmount,← raw_score,← raw_score]
  exact vote_score _ _ b _ _ k
    (Private.measurable D.game A z (fun a ↦ a.player (q z+1)) k
      (fun _ _ ↦ D.measurable_accept _ _ _ _)) (raw_accept S hh b A z k)

theorem flex_gap (z k : Nat) :
    flexAmount S hh b T z k = if b then totalFlex hh S T z k else -totalFlex hh S T z k := by
  let D := ((protocol S hh m q z).derived (Derived.transform (S.enc z) (S.decode z))).tagged
    Derived.tags
  rw [flexAmount,← flex_score,← flex_score]
  exact vote_score _ _ b _ _ k
    (Private.measurable D.game T z (fun a ↦ Tag.compile (Actor.select a)) k
      (fun _ _ ↦ D.measurable_accept _ _ _ _)) (flex_accept S hh b T z k)

theorem raw_upTo (q : Nat → Nat) {p : Bool → Nat → Nat → ℝ≥0∞}
    (both : ∀ v, UpTo (deficit (rawAmount S hh v A q)) (p v)) :
    UpTo (rawKI S hh A q) (fun z k ↦ p true z k + p false z k) := by
  rw [raw_eq]
  have same : rawAmount S hh true A q = totalRaw m q h hh S A :=
    funext fun z ↦ funext fun k ↦ raw_gap S hh true A q z k
  rw [← same]
  exact Residual.paired_upTo (fun z k _ ↦ by rw [raw_gap,raw_gap]; rfl) (both true) (both false)

theorem flex_upTo {p : Bool → Nat → Nat → ℝ≥0∞}
    (both : ∀ v, UpTo (deficit (flexAmount S hh v T)) (p v)) :
    UpTo (flexKI S hh T) (fun z k ↦ p true z k + p false z k) := by
  rw [flex_eq]
  have same : flexAmount S hh true T = totalFlex hh S T :=
    funext fun z ↦ funext fun k ↦ flex_gap S hh true T z k
  rw [← same]
  exact Residual.paired_upTo (fun z k _ ↦ by rw [flex_gap,flex_gap]; rfl) (both true) (both false)

theorem raw_secure (q : Nat → Nat) (both : ∀ v, Lower (rawAmount S hh v A q)) :
    UniformSmall (rawKI S hh A q) := by
  rw [raw_eq]
  have same : rawAmount S hh true A q = totalRaw m q h hh S A :=
    funext fun z ↦ funext fun k ↦ raw_gap S hh true A q z k
  rw [← same]
  exact Residual.paired (fun z k _ ↦ by rw [raw_gap,raw_gap]; rfl) (both true) (both false)

theorem flex_secure (both : ∀ v, Lower (flexAmount S hh v T)) :
    UniformSmall (flexKI S hh T) := by
  rw [flex_eq]
  have same : flexAmount S hh true T = totalFlex hh S T :=
    funext fun z ↦ funext fun k ↦ flex_gap S hh true T z k
  rw [← same]
  exact Residual.paired (fun z k _ ↦ by rw [flex_gap,flex_gap]; rfl) (both true) (both false)

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary

module

public import Proofs.BeeKEM.Security.Alignment
public import Proofs.BeeKEM.Security.Observable

@[expose] public section

namespace Proofs.BeeKEM.Security.PlanB

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

abbrev Randomness (Ω : Nat → Type) (bits : Nat → Nat) :=
  fun z ↦ Coins (Ω z) (Bits (bits z))

abbrev Answers (bits : Nat → Nat) (R : Nat → Type) :=
  fun z ↦ Controller.Reply (bits z) (R z)

structure Protocol (U : Type) [DecidableEq U] (Ω S R : Nat → Type) (P : Nat → Suite)
    (bits : Nat → Nat) [∀ z, MeasurableSpace (Ω z)] where
  controller : ∀ z, Controller U (Ω z) (S z) (R z) (P z) (bits z)
  law : ∀ z, Measure (Ω z)
  prob : ∀ z, IsProbabilityMeasure (law z)

attribute [instance] Protocol.prob

variable {U : Type} [DecidableEq U] {Ω S R W : Nat → Type} {P : Nat → Suite}
  {bits : Nat → Nat} [∀ z, MeasurableSpace (Ω z)]

namespace Protocol

variable (D : Protocol U Ω S R P bits) (A : Family.Players U (Answers bits R))

noncomputable def experiment :
    Family U (Randomness Ω bits) (fun z ↦ Controller.State U (S z) × Nat) (Answers bits R) :=
  Family.ofSource (fun z ↦ (D.controller z).source) D.law (fun z ↦ uniform (bits z))

def runs : Executions U (Randomness Ω bits) P :=
  fun z k b ω ↦ (D.controller z).final (A z) k (fun _ ↦ b) ω

theorem recorded (pub : ∀ z, (D.controller z).Publishes) :
    (D.runs A).Recorded D.experiment A :=
  fun z k _ b ω ↦ (pub z).recorded (A z) k (fun _ ↦ b) ω

theorem perfect (ok : ∀ z k, 1 ≤ k → ∀ b ω, ∀ e ∈ (D.runs A z k b ω).calls, e.ok) :
    (D.runs A).Correct D.experiment.law :=
  Executions.perfect ok

variable [∀ z, Countable (Ω z)] [∀ z, MeasurableSingletonClass (Ω z)]

theorem observable : D.experiment.Observable A :=
  Family.observable_ofSource (fun z ↦ (D.controller z).source) D.law
    (fun z ↦ uniform (bits z)) A

theorem observable_runs : (D.runs A).Observable := by
  intro z k _ b
  exact (D.controller z).source.measurable_finalState (A z) k (fun _ ↦ b)
    fun st ↦ ¬ ((D.controller z).sample st.1.1).Correct

variable {D A} {ε : Nat → ℝ≥0∞} {q : Nat → Nat}

def CallErrors (D : Protocol U Ω S R P bits) (A : Family.Players U (Answers bits R))
    (q : Nat → Nat) (ε : Nat → ℝ≥0∞) : Prop :=
  ∀ z k, 1 ≤ k → ∀ b j, j < q z * (2 * q z + 1) →
    D.experiment.law z {ω | (D.runs A z k b ω).ErrorAt j} ≤ ε z

theorem correct (pub : ∀ z, (D.controller z).Publishes)
    (poly : PolyBound q) (queries : ∀ z, Game.QueryBound (A z) (q z))
    (calls : D.CallErrors A q ε) (small : Negligible ε) :
    (D.runs A).Correct D.experiment.law :=
  Executions.correct (D.observable_runs A) ((D.recorded A pub).bounded queries)
    calls poly poly small

theorem correct_of_law [∀ z, Countable (P z).SK] [∀ z, MeasurableSpace ((P z).DK × (P z).Coins)]
    {ν : ∀ z, Measure ((P z).DK × (P z).Coins)}
    (pub : ∀ z, (D.controller z).Publishes)
    (poly : PolyBound q) (queries : ∀ z, Game.QueryBound (A z) (q z))
    (sampled : ∀ z k, 1 ≤ k → ∀ b j, j < q z * (2 * q z + 1) →
      Sample.UsesLaw (D.experiment.law z) (D.runs A z k b) j (ν z))
    (fixed : ∀ z, FixedMessageCorrect (P z) (ν z) (ε z)) (small : Negligible ε) :
    (D.runs A).Correct D.experiment.law :=
  Executions.correct_of_law (D.observable_runs A) ((D.recorded A pub).bounded queries)
    sampled fixed poly poly small

theorem rejected (queries : ∀ z, Game.QueryBound (A z) (q z))
    (empty : ∀ z k, 1 ≤ k → ∀ i < q z, ∀ ω,
      (D.controller z).active (A z) k (world (q z) i true) i ω = false) :
    D.experiment.Indistinguishable A := by
  refine ⟨D.observable A, _, Negligible.zero, ?_⟩
  intro z k hk
  have zero := Controller.ki_all_rejected (D.experiment.law z)
    ((queries z).budget (D.controller z).source.game) hk (empty z k hk)
  exact le_of_eq (congrArg ENNReal.ofReal zero |>.trans ENNReal.ofReal_zero)

variable [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).PK]
    [∀ z, MeasurableSpace (P z).SK] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] {b : Batch.Blueprint P W} {p : Batch.Sources P W}

structure Localizes (D : Protocol U Ω S R P bits) (A : Family.Players U (Answers bits R))
    (p : Batch.Sources P W) (b : Batch.Blueprint P W) : Prop where
  polyChallenges : PolyBound b.challenges
  polyAdds : PolyBound b.adds
  limits : ∀ z, (D.controller z).Limits (A z) (b.challenges z) (b.adds z)
  equal : ∀ z k, 1 ≤ k → Batch.EqualLength (b.rows z k) (b.challenges z) (p.length z)
  aligned : ∀ z k, 1 ≤ k →
    (D.controller z).AlignedRows (A z) (b.challenges z) k (b.rows z k)
  skipped : ∀ z k, 1 ≤ k → ∀ i < b.challenges z, b.rows z k i = none →
    ∀ᵐ ω ∂D.experiment.law z,
      (D.controller z).active (A z) k (world (b.challenges z) i true) i ω = false
  coupling : ∀ z k, 1 ≤ k → ∀ i < b.challenges z, ∀ d, b.rows z k i = some d →
    d.Presents (D.experiment.law z) (p.tapes z)
      (Batch.event (D.experiment.game z) (A z) (b.challenges z) k i true)
      (Batch.event (D.experiment.game z) (A z) (b.challenges z) k i false)

theorem Localizes.models (loc : D.Localizes A p b)
    (pub : ∀ z, (D.controller z).Publishes) (keep : ∀ z, (D.controller z).AppendOnly) :
    b.Models p D.experiment A where
  observable := D.observable A
  polyChallenges := loc.polyChallenges
  polyAdds := loc.polyAdds
  budget z := (loc.limits z).budget
  legal z k hk :=
    ((loc.aligned z k hk).bounds (pub z) (keep z) (loc.limits z) hk (loc.equal z k hk)).1
  depth z k hk :=
    ((loc.aligned z k hk).bounds (pub z) (keep z) (loc.limits z) hk (loc.equal z k hk)).2
  localViews z k hk :=
    Controller.presents_of_active (D := D.controller z) (loc.skipped z k hk) (loc.coupling z k hk)

theorem Localizes.bound (loc : D.Localizes A p b)
    (pub : ∀ z, (D.controller z).Publishes) (keep : ∀ z, (D.controller z).AppendOnly)
    (z k : Nat) (hk : 1 ≤ k) :
    (D.experiment.game z).ki (D.experiment.law z) (A z) k ≤
      2 * (b.challenges z : ℝ) * (Nat.clog 2 (b.adds z + 2) : ℝ) *
        ((b.compile.left z k).gap (p.nikeGame z) +
          (b.compile.right z k).gap (p.encryptionGame z)) :=
  (loc.models pub keep).bound z k hk

variable {efficient : Family.Players U (Answers bits R) → Prop}
  {fastH : Batch.NikePrograms P W → Prop} {fastE : Batch.SePrograms P W → Prop}

theorem secure (pub : ∀ z, (D.controller z).Publishes)
    (keep : ∀ z, (D.controller z).AppendOnly)
    (nike : Averaging.Secure p.nikeGame (fun a ↦ fastH a ∧ Batch.HKR.Admissible a))
    (se : Averaging.Secure p.encryptionGame (fun a ↦ fastE a ∧ Batch.CPA.Admissible p.length a))
    (localize : ∀ a, efficient a → ∃ table : Batch.Blueprint P W,
      D.Localizes a p table ∧ fastH table.compile.left ∧ fastE table.compile.right) :
    D.experiment.Secure efficient := by
  apply Batch.secure nike se
  intro a ha
  obtain ⟨table, loc, left, right⟩ := localize a ha
  exact ⟨table, loc.models pub keep, left, right⟩

theorem main (pub : ∀ z, (D.controller z).Publishes)
    (keep : ∀ z, (D.controller z).AppendOnly)
    (nike : Averaging.Secure p.nikeGame (fun a ↦ fastH a ∧ Batch.HKR.Admissible a))
    (se : Averaging.Secure p.encryptionGame (fun a ↦ fastE a ∧ Batch.CPA.Admissible p.length a))
    (localize : ∀ a, efficient a → ∃ table : Batch.Blueprint P W,
      D.Localizes a p table ∧ fastH table.compile.left ∧ fastE table.compile.right)
    (reliable : ∀ a, efficient a → ∃ q ε, PolyBound q ∧
      (∀ z, Game.QueryBound (a z) (q z)) ∧ D.CallErrors a q ε ∧ Negligible ε) :
    D.experiment.Secure efficient ∧
      ∀ a, efficient a → (D.runs a).Correct D.experiment.law := by
  refine ⟨secure pub keep nike se localize, ?_⟩
  intro a ha
  obtain ⟨q, ε, poly, queries, calls, small⟩ := reliable a ha
  exact correct pub poly queries calls small

end Protocol
end Proofs.BeeKEM.Security.PlanB

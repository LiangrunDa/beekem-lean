import Scratch.BeeKEMPPT.TickObservation
import Scratch.BeeKEMPPT.TickCriterion

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.TickTree

open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open Batch.Path (diff)
open scoped ENNReal

open IdealSecret SingleChallenge MeasureTheory

section
variable {U R Ω X : Type} [MeasurableSpace Ω] (G : Game U Ω X R)
    (μ : Measure Ω) (k : ℕ) (A : Ω → Game.Player U R) (f : Ω → Observation U R → Bool)

noncomputable def passing (b : Bool) : ℝ :=
  μ.real {ω | let t := G.run (A ω) k (fun _ ↦ b) ω
              BeePred t.dag k t.log ∧ f ω (observe G k ω (fun _ ↦ b) (A ω)) = true}

theorem tested (b : Bool) :
    passing G μ k A f b =
      μ.real {ω | Game.Accept k true (G.run (test (A ω) (f ω)) k (fun _ ↦ b) ω)} := by
  apply congrArg (Measure.real μ)
  ext ω
  exact (accept G k ω _ _ _).symm

end

variable {P : ℕ → Suite} {bits m q h r : ℕ → ℕ} {σ : ℕ → Type}
    (S : Setup P bits) (hh : ∀ z, 0 < h z)
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

abbrev Record (P : ℕ → Suite) (bits m : ℕ → ℕ) (z : ℕ) :=
  Observation (User (m z)) (Cost.Exposed.AnswerTo (User (m z)) (P z) (bits z))

theorem raw_passing (sec : RawAll hh S m q) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → ∀ (A : Unmarked P bits m q z)
      (f : Record P bits m z → Bool),
      ENNReal.ofReal |diff (passing (protocol S hh m q z).controller.source.game
        (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))) k
        (fun _ ↦ A.val) (fun _ ↦ f))| ≤ ε z := by
  obtain ⟨ε,ne,le⟩ := raw_all S hh sec
  refine ⟨ε,ne,fun z k hk A f ↦ ?_⟩
  simp only [diff,tested]
  exact le z k hk ⟨test A.val f,test_bound _ f A.property⟩

theorem flex_passing (sec : FlexAll hh S m q) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → ∀ (T : Marked P bits m q z)
      (f : (Wide.Slot (q z) → (P z).PK) → Record P bits m z → Bool),
      ENNReal.ofReal |diff (passing ((protocol S hh m q z).derived
        (Derived.transform (S.enc z) (S.decode z))).game
        (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))) k
        (fun ω ↦ T.val (Derived.tags ω.1)) (fun ω ↦ f (Derived.tags ω.1)))| ≤ ε z := by
  obtain ⟨ε,ne,le⟩ := flex_all S hh sec
  refine ⟨ε,ne,fun z k hk T f ↦ ?_⟩
  simp only [diff,tested]
  exact le z k hk ⟨fun ids ↦ test (T.val ids) (f ids),
    fun ids ↦ test_bound _ _ (T.property ids)⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.TickTree

module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingTriadFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Triad

open IdealSecret Wide MeasureTheory SingleChallenge
open Varying (height)

section

variable {X S R : Type} [MeasurableSpace X]

structure Observed (G : Game Member X S R) (μ : Measure X)
    (A : Option Bool → Game.Player Member R) (k r d : Nat) : Prop where
  parallel : ∀ w ω, Parallel k r d (G.run (A none) k w ω)
  ideal : ∀ c, G.outputProb μ (A c) k true (fun _ ↦ false) =
    if 0 < k ∧ k ≤ r then target c else 0
  split : ∀ b w,
    μ.real {ω | Branch k r d b (G.run (A none) k w ω)} = G.outputProb μ (A (some b)) k true w

variable {Ω : Type} {P : Suite} {n : Nat} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Data Member Ω P (n+1))
    (f : Transform Ω (n+1)) (k r d : Nat)

theorem observed {G : Game Member (Coins Ω (Bits (n+1))) S R}
    {A : Option Bool → Game.Player Member R}
    (same : ∀ branch w ω, G.run (A branch) k w ω = play D f k r d branch w ω) :
    Observed G (law μ (uniform (n+1))) A k r d := by
  refine ⟨?_,?_,?_⟩
  · intro w ω
    rw [same]
    exact parallel _ _ _ _ _ _ _ _
  · intro c
    rw [←curve μ D f k r d c]
    unfold Game.outputProb
    exact congrArg _ (Set.ext fun ω ↦ iff_of_eq (congrArg (Game.Accept k true) (same c _ ω)))
  intro b w
  simp only [Game.outputProb,same]
  exact congrArg _ (Set.ext fun ω ↦ (split_score D f k r d b w ω).symm)

end

section

variable {Ω S R : Nat → Type} [∀ z, MeasurableSpace (Ω z)]

def Frequent (F : Family Member Ω S R) (X : Family.Players Member R) (r d : Nat → Nat) : Prop :=
  ∃ z₀, ∀ z ≥ z₀, ∀ k, 0 < k → k ≤ r z → ∀ b,
    1/8 ≤ (F.law z).real {ω | Branch k (r z) (d z) b
      ((F.game z).run (X z) k (fun _ ↦ true) ω)}

theorem frequent {F : Family Member Ω S R} {A : Option Bool → Family.Players Member R}
    {r d : Nat → Nat} (ok : ∀ z k,
      Observed (F.game z) (F.law z) (fun b ↦ A b z) k (r z) (d z))
    (ki : ∀ b, F.Indistinguishable (A (some b))) :
    Frequent F (A none) r d := by
  obtain ⟨s,h⟩ := close (ki false).2
  obtain ⟨t,g⟩ := close (ki true).2
  refine ⟨max s t,?_⟩
  intro z le k pos wait b
  have limit :
      (F.game z).outputProb (F.law z) (A (some b) z) k true (fun _ ↦ false) - 1/8 ≤
      (F.game z).outputProb (F.law z) (A (some b) z) k true (fun _ ↦ true) := by
    cases b
    · exact h z (max_le_iff.mp le).1 k pos
    exact g z (max_le_iff.mp le).2 k pos
  rw [(ok z k).split]
  rw [(ok z k).ideal (some b),ite_eq_left ⟨pos,wait⟩,target] at limit
  exact le_trans (by norm_num : (1 : ℝ)/8 ≤ 1/4 - 1/8) limit

end

variable {P : Nat → Suite} {n : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (A : Setup P (width n)) (r d : Nat → Nat)

noncomputable abbrev original :=
  protocol (queries r d) (height (queries r d)) (Varying.positive (queries r d)) A.K A.e A.S 2

noncomputable abbrev exposed :=
  Derived.family 2 (queries r d) (height (queries r d)) (Varying.positive (queries r d))
    A.K A.e A.S A.enc A.decode

def system (z : Nat) :=
  generate 2 (queries r d z) (height (queries r d) z) (Varying.positive (queries r d) z)
    (A.K z) (A.e z)

noncomputable def drawsAt (z : Nat) :=
  draws (A.S z) 2 (queries r d z) (height (queries r d) z)

instance (z : Nat) : IsProbabilityMeasure (drawsAt A r d z) := by
  unfold drawsAt
  infer_instance

theorem plain_observed (z k : Nat) :
    let F := (original A r d).experiment
    Observed (F.game z) (F.law z) (fun b ↦ plain P n r d b z) k (r z) (d z) := by
  apply observed (drawsAt A r d z) (system A r d z) Data.unchanged
  intro branch w ω
  exact ((system A r d z).original_run k w ω _).symm

theorem derived_observed (z k : Nat) :
    let F := exposed A r d
    Observed (F.game z) (F.law z) (fun b ↦ derived P n r d b z) k (r z) (d z) := by
  apply observed (drawsAt A r d z) (system A r d z)
    (Derived.transform (A.enc z) (A.decode z))
  intro branch w ω
  exact Source.compiled_run _ _ _ _ _ (fun _ ↦ (dispatch (P z) (n z) (r z) (d z) branch).player)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Triad

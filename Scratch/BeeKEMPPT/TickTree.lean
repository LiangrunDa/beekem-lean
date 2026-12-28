import Proofs.BeeKEM.Security.VisibleRouteSecurity

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.TickTree

open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open Batch.Path (diff)
open scoped ENNReal

section Reify

variable {U R : Type}

/-- A bounded deterministic reply tree can itself be stored as the abstract Tick state. -/
def tree (A : Game.Player U R) : Actor U R (Strategy U R) where
  boot y := ⟨A y,1⟩
  move s := match s with
    | .stop b => ⟨.inl b,1⟩
    | .ask r _ => ⟨.inr r,1⟩
  resume s y := match s with
    | .stop b => ⟨.stop b,1⟩
    | .ask _ f => ⟨f y,1⟩

theorem within (A : Game.Player U R) (n : ℕ) : (tree A).Within n 1 :=
  Actor.within_of_steps _ _ (fun _ ↦ le_rfl) (fun s ↦ by cases s <;> exact le_rfl)
    (fun s _ ↦ by cases s <;> exact le_rfl)

theorem compile (A : Game.Player U R) (n : ℕ) (s : Strategy U R) (hs : s.Within n) :
    (tree A).compile n s = s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | stop b => rfl
    | ask => contradiction
  | succ n ih =>
    cases s with
    | stop b => rfl
    | ask r f =>
      change Strategy.ask r (fun y ↦ (tree A).compile n (f y)) = Strategy.ask r f
      exact congrArg (Strategy.ask r) (funext fun y ↦ ih (f y) (hs y))

theorem player (A : Game.Player U R) (n : ℕ) (hs : Game.QueryBound A n) :
    (tree A).player n = A :=
  funext fun y ↦ compile A n _ (hs y)

end Reify

section Uniform

variable {I : ℕ → Type} (p : ∀ z : ℕ, ℕ → I z → ℝ≥0∞)

def Together : Prop :=
  ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → ∀ i, p z k i ≤ ε z

/-- The diagonal choice occurs entirely in the definition of a family of trees. -/
theorem together_iff (i₀ : ∀ z, I z) :
    Together p ↔ ∀ f : ∀ z, I z, UniformSmall (fun z k ↦ p z k (f z)) := by
  constructor
  · rintro ⟨ε,ne,le⟩ f
    exact ⟨ε,ne,fun z k hk ↦ le z k hk _⟩
  intro ok
  let g := fun z k ↦ ⨆ i, p z k i
  suffices hg : UniformSmall g by
    obtain ⟨ε,ne,le⟩ := hg
    exact ⟨ε,ne,fun z k hk i ↦ (le_iSup (p z k) i).trans (le z k hk)⟩
  apply UniformSmall.iff_schedules.mpr
  intro k hk d
  have pick (z : ℕ) : ∃ i, ((z : ℝ≥0∞)^d * p z (k z) i ≤ 1 →
      ∀ j, (z : ℝ≥0∞)^d * p z (k z) j ≤ 1) := by
    by_cases ha : ∀ j, (z : ℝ≥0∞)^d * p z (k z) j ≤ 1
    · exact ⟨i₀ z, fun _ ↦ ha⟩
    push Not at ha
    obtain ⟨i,hi⟩ := ha
    exact ⟨i, fun le ↦ (hi.not_ge le).elim⟩
  choose f hf using pick
  obtain ⟨n,hn⟩ := (ok f).schedule k hk d
  refine ⟨n, fun z hz ↦ ?_⟩
  unfold g
  rw [ENNReal.mul_iSup]
  exact iSup_le (hf z (hn z hz))

theorem avg_bound {n : ℕ} (pos : 0 < n) {a : Fin n → ℝ} {c : ℝ≥0∞}
    (ok : ∀ i, ENNReal.ofReal |a i| ≤ c) : ENNReal.ofReal |mean a| ≤ c := by
  by_cases top : c = ⊤
  · exact top ▸ le_top
  have h' : ∀ i, |a i| ≤ c.toReal := fun i ↦ (ENNReal.ofReal_le_iff_le_toReal top).mp (ok i)
  have h := Phase.Learning.BatchFit.Prune.mean_abs_le (b := fun _ ↦ c.toReal) h'
  rw [mean_const pos] at h
  exact (ENNReal.ofReal_le_iff_le_toReal top).mpr h

end Uniform

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.TickTree

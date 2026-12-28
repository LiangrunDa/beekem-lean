module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookTerm

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Residual (Amount magnitude)
open scoped ENNReal

def UpTo (p q : Nat → Nat → ℝ≥0∞) : Prop :=
  ∃ e, UniformSmall e ∧ ∀ z k, 1 ≤ k → p z k ≤ q z k + e z k

namespace UpTo

variable {p q r : Nat → Nat → ℝ≥0∞}

theorem mono (h : UpTo p q) (le : ∀ z k, 1 ≤ k → q z k ≤ r z k) :
    UpTo p r := by
  obtain ⟨e,small,b⟩ := h
  exact ⟨e,small,fun z k hk ↦ (b z k hk).trans (add_le_add (le z k hk) le_rfl)⟩

theorem left (h : UpTo q r) (le : ∀ z k, 1 ≤ k → p z k ≤ q z k) :
    UpTo p r := by
  obtain ⟨e,small,b⟩ := h
  exact ⟨e,small,fun z k hk ↦ (le z k hk).trans (b z k hk)⟩

theorem trans (a : UpTo p q) (b : UpTo q r) : UpTo p r := by
  obtain ⟨x,s,h⟩ := a
  obtain ⟨y,t,j⟩ := b
  refine ⟨_,t.add s,fun z k hk ↦ ?_⟩
  rw [← add_assoc]
  exact (h z k hk).trans (add_le_add (j z k hk) le_rfl)

theorem small (h : UpTo p q) (s : UniformSmall q) : UniformSmall p := by
  obtain ⟨_,t,b⟩ := h
  exact (s.add t).mono b

theorem all (ok : ∀ d, ∃ q, Accuracy d q ∧ UpTo p q) : UniformSmall p := by
  apply UniformSmall.by_approximation
  intro d
  obtain ⟨q,a,r,s,b⟩ := ok d
  exact ⟨q,r,a,s,b⟩

theorem estimate {q h L : Nat → Nat} {a u v : Amount} {cost : Bool → Amount}
    (bound : Phase.Auto.Estimate (fun _ ↦ 1) q h L a cost u v)
    (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (test : ∀ b, UniformSmall (magnitude (cost b))) :
    UpTo (magnitude a) (magnitude v) := by
  have c := fun b ↦ Phase.Auto.charge_small pq ph pl (test b)
  refine ⟨_,(c false).add (c true),?_⟩
  intro z k hk
  simp only [magnitude, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_add (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  have le := (bound z k hk).covered
  simp only [Nat.cast_one, div_one] at le
  exact ENNReal.ofReal_le_ofReal (le.trans (add_le_add (le_abs_self _) le_rfl))

end UpTo

end Proofs.BeeKEM.Security.Live.Phase.Private.Window

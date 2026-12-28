module

public import Proofs.BeeKEM.Security.SelectLevelsBiasExample

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

def WithinBracket (q R : Nat → Nat) (u : Nat → Amount) : Prop :=
  ∀ (b : Bool) (a : Nat), ∃ l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ r ≤ R z, (z : ℝ≥0∞)^a * ENNReal.ofReal (oriented b (u r z k)) ≤ 1

namespace TailClose.Control

variable {p : Amount} {t g u : Nat → Amount} {R : Nat → Nat}
    (ok : Control q p t g (fun z ↦ R z+1)) (tail : ∀ r, t (r+1) = u r)

include ok tail

theorem pending (j : Nat → Nat → Nat) (le : ∀ z k, 1 ≤ k → j z k ≤ R z) :
    Residual.Close p (fun z k ↦ u (j z k) z (clipped q z k)) := by
  simpa only [tail] using ok.select (fun z k ↦ j z k+1)
    (fun z k pos ↦ Nat.succ_le_succ (le z k pos))

theorem side (test : WithinBracket q R u) (b : Bool) :
    UniformSmall fun z k ↦ ENNReal.ofReal (oriented b (p z k)) := by
  choose j mem low using fun z k ↦ Finset.exists_min_image (Finset.range (R z+1))
    (fun i ↦ ENNReal.ofReal (oriented b (u i z (clipped q z k))))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have close := ok.pending tail j (fun z k _ ↦ Nat.le_of_lt_succ (Finset.mem_range.mp (mem z k)))
  have small : UniformSmall fun z k ↦
      ENNReal.ofReal (oriented b (u (j z k) z (clipped q z k))) := by
    apply UniformSmall.iff_accuracy.mpr
    intro a
    obtain ⟨l,find⟩ := test b a
    refine ⟨l,fun z hz k pos ↦ ?_⟩
    obtain ⟨r,hr,tiny⟩ := find z hz _ (clipped_pos q z pos) (clipped_le q z k)
    exact (mul_le_mul_right (low z k r (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))) _).trans tiny
  unfold Residual.Close at close
  exact (small.add close).mono fun z k _ ↦ orient_le b _ _

theorem within_iff : UniformSmall (magnitude p) ↔ WithinBracket q R u := by
  constructor
  · intro small b a
    have near := ok.pending tail (fun _ _ ↦ 0) (fun _ _ _ ↦ Nat.zero_le _)
    obtain ⟨l,low⟩ := (near.iff_small.mp small).accuracy a
    refine ⟨l,fun z hz k pos le ↦ ⟨0,Nat.zero_le _,?_⟩⟩
    have cap : clipped q z k = k := min_eq_left le
    have h := low z hz k pos
    simp only [magnitude,cap] at h
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _).trans h
    cases b
    · exact neg_le_abs _
    exact le_abs_self _
  intro test
  refine ((ok.side tail test true).add (ok.side tail test false)).mono fun z k _ ↦ ?_
  rcases le_total 0 (p z k) with pos|neg
  · rw [magnitude,abs_of_nonneg pos]
    exact le_self_add
  rw [magnitude,abs_of_nonpos neg]
  exact le_add_self

end TailClose.Control

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

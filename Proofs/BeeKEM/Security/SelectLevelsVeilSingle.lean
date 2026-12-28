module

public import Proofs.BeeKEM.Security.SelectLevelsVeilBest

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

namespace Disclosure

open Agreement
open Pinned (Schedule)

variable (pq : PolyBound q) (s : Schedule q) (j : Index s)

def atIndex (m : Nat → Nat) (b : Bool) : Policy m where
  plan z := Veil.row _ (s.win z) (j z).1.val ((j z).2.val + b.toNat)
  cheap := by
    refine ⟨_,(pq.add (PolyBound.const 2)).add (PolyBound.const 5),fun z ↦
      Veil.row_paid (s.cap z) ?_⟩
    have le := (j z).2.isLt.trans_le (s.cap z)
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    omega

include pq in
theorem single_of_all {F : Curve m}
    (yes : ∀ u : Policy m, UniformSmall (magnitude fun z k ↦ F z k (u.plan z))) :
    Single F q := by
  intro t a
  have pay (b : Bool) := (yes (atIndex pq t a m b)).schedule t.win t.pos
  apply ((pay true).add (pay false)).mono
  intro z
  change ENNReal.ofReal |changeAt F t a z| ≤
    ENNReal.ofReal |atRow F z (t.win z) (a z).1.val ((a z).2.val+1)| +
      ENNReal.ofReal |atRow F z (t.win z) (a z).1.val (a z).2.val|
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub _ _)

include pq in
theorem Single.transfer {F : Curve m} {t : Amount} (each : Single F q)
    (start : UniformSmall (magnitude fun z k ↦ atRow F z k 0 0))
    (finish : ∀ z k, atRow F z k (q z+1) 0 = t z k)
    (cap : ∀ z k, t z k = t z (clipped q z k)) :
    UniformSmall (magnitude t) := by
  have bound := (window_iff q _).mpr (Single.close pq each)
  have close : Residual.Close t (fun z k ↦ atRow F z (clipped q z k) 0 0) := by
    refine bound.mono fun z k _ ↦ ?_
    simp only [magnitude,finish]
    rw [cap z k]
  obtain ⟨ε,small,h⟩ := start
  exact close.transfer ⟨ε,small,fun z k pos ↦
    h z _ (clipped_pos q z pos)⟩

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

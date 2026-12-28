module

public import Proofs.BeeKEM.Security.PhaseEvent
public import Proofs.BeeKEM.Security.Indistinguishability

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω : Type} {P : Suite} {n k lo hi : Nat}

variable {N Q : Nat}

structure Partition (Q N : Nat) where
  ends : Nat → Nat
  positive : 0 < N
  ordered : Monotone ends
  start : ends 0 = 0
  finish : ends N = Q

namespace Partition

def singles (q : Nat) : Partition (q+1) (q+1) :=
  ⟨id, Nat.succ_pos q, monotone_id, rfl, rfl⟩

def whole (Q : Nat) : Partition Q 1 :=
  ⟨fun i ↦ i*Q, by decide, fun _ _ le ↦ Nat.mul_le_mul_right _ le,
    Nat.zero_mul _, Nat.one_mul _⟩

variable (J : Partition Q N) (i : Fin N)

def left := J.ends i.val
def right := J.ends (i.val+1)
theorem ord : J.left i ≤ J.right i := J.ordered (Nat.le_succ _)
theorem le : J.right i ≤ Q := (J.ordered i.isLt).trans_eq J.finish

end Partition

variable [DecidableEq U] (D : Data U Ω P n) [MeasurableSpace Ω] (μ : Measure Ω)
  [Countable Ω] [MeasurableSingletonClass Ω] [IsFiniteMeasure μ] (k : Nat)

theorem original (J : Partition Q N) {A : Player U P n} (bound : Game.QueryBound A Q) :
    ∃ i : Fin N, ∃ p : Fin (J.left i) → Bits n,
      D.controller.source.game.ki (law μ (uniform n)) A k ≤ (N : ℝ) *
        D.controller.source.game.ki (law μ (uniform n)) (player k (J.right i) p A) k := by
  obtain ⟨i,p,h⟩ := select D Data.unchanged (fun _ ↦ A) k μ N J.positive J.ends J.start J.ordered
    (fun _ ↦ (bound.mono J.finish.ge).hybrid _ _)
  refine ⟨i,p,?_⟩
  simpa only [gap,Data.derivedEvent,D.original,Game.ki,Game.outputProb,Partition.right] using! h

theorem exported (J : Partition Q N) (f : Transform Ω n)
    {V : Type} (tag : Ω → V) {A : V → Player U P n}
    (bound : ∀ t, Game.QueryBound (A t) Q) :
    ∃ i : Fin N, ∃ p : Fin (J.left i) → Bits n,
      ((D.derived f).tagged tag).game.ki (law μ (uniform n)) (Tag.compile A) k ≤ (N : ℝ) *
        ((D.derived f).tagged tag).game.ki (law μ (uniform n))
          (Tag.compile fun t ↦ player k (J.right i) p (A t)) k := by
  obtain ⟨i,p,h⟩ := select D f (fun x ↦ A (tag x)) k μ N J.positive J.ends J.start J.ordered
    (fun _ ↦ ((bound _).mono J.finish.ge).hybrid _ _)
  refine ⟨i,p,?_⟩
  simpa only [gap,Data.derivedEvent,Game.ki,Game.outputProb,Source.compiled_run,Partition.right]
    using! h

theorem one {q : Nat} {A : Player U P n} (bound : Game.QueryBound A (q+1)) :
    ∃ B : Player U P n, Game.QueryBound B (q+1) ∧
      (∀ d, D.controller.source.game.HybridBudget B d 1) ∧
      D.controller.source.game.ki (law μ (uniform n)) A k ≤ ((q+1 : Nat) : ℝ) *
        D.controller.source.game.ki (law μ (uniform n)) B k := by
  obtain ⟨i,p,h⟩ := original D μ k (Partition.singles q) bound
  refine ⟨_,limit _ _ _ bound,?_,h⟩
  intro d
  have cap := budget D.controller.source.game k (i.val+1) p A d
  simpa only [Partition.left, Partition.right, Partition.singles, id, Nat.add_sub_cancel_left] using cap

end Proofs.BeeKEM.Security.Live.Phase

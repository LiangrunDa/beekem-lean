module

public import Proofs.BeeKEM.Security.CommonStart
public import Proofs.BeeKEM.Security.CommonReads
public import Proofs.BeeKEM.Security.LotteryMeasure
public import Proofs.BeeKEM.Security.ResidualScore
public import Proofs.BeeKEM.Security.GeneralWalletMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

structure Design (m q k L M : Nat) where
  ok : Residual.Rule m
  choose : Transcript (User m) → Fin L → Bool
  mask : Fin L → Mask m q
  count : ∀ t, Game.Accept k true t → ok t = true →
    (Finset.univ.filter fun r ↦ choose t r).card = M

variable (J : Design m q k L M)

def cell (r : Fin L) : Component m q where
  mask := J.mask r
  test t := (verdict k t && J.ok t) && J.choose t r

theorem cell_iff (r : Fin L) (t : Transcript (User m)) :
    (cell J r).Accept t ↔ (Game.Accept k true t ∧ J.ok t = true) ∧ J.choose t r = true := by
  rw [Component.Accept, cell, Bool.and_eq_true, Bool.and_eq_true]
  exact and_congr (and_congr (verdict_iff k t) Iff.rfl) Iff.rfl

theorem guess (r : Fin L) (t : Transcript (User m)) (yes : (cell J r).Accept t) :
    t.guess = true := ((cell_iff J r t).mp yes).1.1.2

structure Sound (use : User m → Nat → Prop) : Prop where
  includes : ∀ r, Includes (cell J r) use
  enough : ∀ r t, Timing.Actual t.dag t.log → (cell J r).Accept t →
    (J.mask r).Rostered t.dag t.log ∧ (J.mask r).OutsideWallet t.log k

variable {Ω : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem weight (queries : ∀ x, Game.QueryBound (B x) (q+1)) (b : Bool) :
    ∑ r, (law μ (uniform n)).real
      (Position.stage (D.derivedView f B k) (cell J r).Accept (cut q b)) =
    M * ((law μ (uniform n)).real (D.derivedEvent f B k b) - Residual.rate J.ok D f B k μ b) := by
  let T := D.derivedView f B k
  let E := Position.stage T (Game.Accept k true) (cut q b)
  let O := Position.stage T (Residual.outside J.ok k) (cut q b)
  let ν := law μ (uniform n)
  have all : ν.real (D.derivedEvent f B k b) = ν.real E := by
    cases b
    · exact congrArg ENNReal.toReal (D.derived_last f B k μ queries)
    · rw [D.derived_first]; rfl
  have miss : Residual.rate J.ok D f B k μ b = ν.real O := by
    cases b
    · exact congrArg ENNReal.toReal (Residual.last J.ok D f B k μ queries)
    · rw [Residual.rate, Residual.first]; rfl
  have sub : O ⊆ E := fun _ ho ↦ ho.1
  have me : MeasurableSet E := (Position.stage_past _ _ _).measurableSet
  have mo : MeasurableSet O := (Position.stage_past _ _ _).measurableSet
  let run := fun w : Coins Ω (Bits n) ↦ (T w.1).eval (ReadTree.cut (cut q b) w.2)
  have hit (w) : w ∈ E \ O ↔ Game.Accept k true (run w) ∧ J.ok (run w) = true := by
    change (Game.Accept k true (run w) ∧ ¬ (Game.Accept k true (run w) ∧ J.ok (run w) = false)) ↔ _
    cases yes : J.ok (run w) <;> simp
  rw [miss, all, ← measureReal_sdiff sub mo]
  refine Lottery.measure_sum ν (E \ O) _ (fun w ↦ J.choose (run w)) (me.diff mo)
    (fun _ ↦ (Position.stage_past _ _ _).measurableSet) ?_ ?_
  · intro w hw
    exact J.count _ ((hit w).mp hw).1 ((hit w).mp hw).2
  · intro w r
    exact (cell_iff J r (run w)).trans (and_congr_left' (hit w).symm)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common

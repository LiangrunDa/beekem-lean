module

public import Proofs.BeeKEM.Security.PathTransfer
public import Proofs.BeeKEM.Security.PublicMatch
public import Proofs.BeeKEM.Security.CostPredicate
public import Proofs.BeeKEM.Security.Concurrent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open MeasureTheory IdealSecret SingleChallenge Batch.Path

abbrev Simulator (U : Type) (P : Suite) (W : Type) (n q h : Nat) :=
  W → P.PK → P.PK → (Fin h → Version P) → Render U P n q

variable {U Ω W : Type} {P : Suite} {n q h : Nat} [DecidableEq U]
    (D : Data U Ω P n) (A : Game.Player U (Controller.Reply n (Reply U P))) (k : Nat)
    (fill : P.SK) (M : Simulator U P W n q h)

def verdict (k : Nat) (t : Transcript U) : Bool :=
  (Cost.check t.dag k t.log).value && t.guess

theorem verdict_iff (t : Transcript U) : verdict k (Public.visible t) = true ↔
    Game.Accept k true t := by
  simp only [verdict, Public.visible, Game.Accept, Bool.and_eq_true, Cost.check_iff]

namespace Data

def replay : Replay P W (Transcript U) n h where
  encode := D.encode
  fill := fill
  recover w a b vs := (M w a b vs).resume k A (D.encode fill)
  check := verdict k

def Fits {width : Fin h → Nat} (x : Position.Input Ω (Bits n) q)
    (y : Input P W width) : Prop :=
  (M y.1.2 y.1.1.1 y.1.1.2.1 (versions y.1.1.2 y.2)).Matches k A (D.encode fill) D x
    (D.encode y.1.1.2.2)

theorem select_eq {width : Fin h → Nat} {x : Position.Input Ω (Bits n) q}
    {y : Input P W width} (m : D.Fits A k fill M x y) :
    Position.select (D.controller.tree A k) Public.visible (D.encode fill) x =
      (D.replay A k fill M).selected y :=
  Render.Matches.select m

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [MeasurableSpace Ω] {μ : Measure Ω} {S : Sources P W} {width : Fin h → Nat}
    (C : Coupling μ S n q width)

noncomputable def mismatch : ℝ :=
  C.error (D.controller.tree A k) Public.visible (D.replay A k fill M)

theorem mismatch_zero (same : ∀ᵐ x ∂C.joint, D.Fits A k fill M (C.left x) (C.right x)) :
    D.mismatch A k fill M C = 0 :=
  C.exact_error _ _ _ (same.mono fun _ e ↦ D.select_eq A k fill M e)

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ]

theorem position_bound :
    |diff (Position.prob μ (uniform n) (D.controller.tree A k) (Game.Accept k true) q)| ≤
      (D.replay A k fill M).delivery.expense width S + 2 * D.mismatch A k fill M C :=
  C.bound _ Public.visible (D.replay A k fill M) (verdict_iff k)

theorem path_bound (queries : Game.QueryBound A q) :
    D.controller.source.game.ki (law μ (uniform n)) A k ≤ (q : ℝ) *
      ((D.replay A k fill M).delivery.expense width S + 2 * D.mismatch A k fill M C) := by
  rw [D.identity μ queries k]
  exact mul_le_mul_of_nonneg_left (D.position_bound A k fill M C) (Nat.cast_nonneg _)

theorem exact_path_bound (queries : Game.QueryBound A q)
    (same : ∀ᵐ x ∂C.joint, D.Fits A k fill M (C.left x) (C.right x)) :
    D.controller.source.game.ki (law μ (uniform n)) A k ≤
      (q : ℝ) * (D.replay A k fill M).delivery.expense width S := by
  simpa only [D.mismatch_zero A k fill M C same, mul_zero, add_zero] using
    D.path_bound A k fill M C queries

end Data
end Proofs.BeeKEM.Security.Live

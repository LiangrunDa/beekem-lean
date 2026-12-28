module

public import Proofs.BeeKEM.Security.LinearPool

@[expose] public section

namespace Proofs.BeeKEM.Security.Linear

open MeasureTheory Batch.Path Averaging Finset
open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W α Ω : Type} {n h N Q : Nat}
    (D : Cells P W n h N Q) (F : Roots P W n h N Q)

def compile (f : Pool.Delivery P W n h N → Bool × Fin h → α) : Sampler α where
  challenges := Q
  layers := h
  active _ := h
  table j := if lt : j < Q then plan (fun b l ↦ f (D ⟨j, lt⟩ b) (true, l)) 0 else Batch.idle

def nike := compile D Wave.key
def se := compile D Wave.message
def publicProgram := Wave.publicProgram (diagonal F)

theorem allows (f : Pool.Delivery P W n h N → Bool × Fin h → α)
    {ok : α → Prop} (legal : ∀ C d, ok (f C d)) : (compile D f).Allows ok := by
  intro j lt l _
  change j < Q at lt
  simp only [compile, dite_eq_left lt]
  apply Row.allows
  · intro r hr
    simp only [plan, dite_eq_left hr, Slot.Allows]
    exact legal _ _
  · intro r hr
    simp only [plan, dite_eq_left hr, Slot.Allows]
    exact legal _ _

theorem nike_allows : (nike D).Allows (fun B ↦ B.count ≤ N) :=
  allows D Wave.key (fun _ _ ↦ le_rfl)

theorem se_allows (len : P.SK → Nat) (same : ∀ x y, len x = len y) :
    (se D).Allows (fun B ↦ B.count ≤ N ∧ B.EqualLength len) :=
  allows D Wave.message (fun C d ↦ ⟨le_rfl, C.legal d.1 d.2 len (fun _ ↦ same _ _)⟩)

theorem row_rate (f : Pool.Delivery P W n h N → Bool × Fin h → α)
    (H : α → Bool → ℝ) (j : Fin Q) (b : Bool) :
    (∑ l ∈ range (2*h), prob H (((compile D f).table j.val).slot h h l) b) / (2 * (h : ℝ)) =
      cell D (fun C d ↦ H (f C d)) j b := by
  simp only [compile, dite_eq_left j.isLt, cell, avg, uniform, sum_range_one, Nat.cast_one, mul_one]
  congr 1
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [Row.slot, plan]
  split_ifs <;> rfl

theorem compile_prob (f : Pool.Delivery P W n h N → Bool × Fin h → α)
    (H : α → Bool → ℝ) (b : Bool) :
    (compile D f).prob H b = Wave.average (cell D (fun C d ↦ H (f C d))) b := by
  unfold Sampler.prob uniform
  change (∑ j ∈ range Q, ∑ l ∈ range (2*h), prob H (((compile D f).table j).slot h h l) b) /
    (2 * (Q : ℝ) * h) = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Wave.average, ← row_rate D f H, ← sum_div, div_div]
  rw [mul_right_comm]

def run (f : Pool.Delivery P W n h N → Bool × Fin h → Bool → Ω → Bool) :=
  Wave.select (fun j ↦ Averaging.run 1 h (fun _ ↦ h) (plan Prod.mk) (route D f j))

def runH := run D Pool.Delivery.hkrAt
def runE := run D Pool.Delivery.cpaAt

theorem run_law [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Pool.Delivery P W n h N → Bool × Fin h → Bool → Ω → Bool)
    (p : Pool.Delivery P W n h N → Bool × Fin h → Bool → ℝ)
    (law : ∀ C d b, μ.real {x | f C d b x = true} = p C d b) (b : Bool) :
    ((Position.draw Q).prod ((Averaging.draw 1 h).prod μ)).real {x | run D f b x = true} =
      Wave.average (cell D p) b := by
  apply Wave.select_law _ _ _ (fun _ _ ↦ measurable_of_countable _)
  intro j w
  have eq : Averaging.primitiveProb μ (route D f j) = route D p j :=
    funext fun d ↦ funext fun u ↦ law _ _ u
  simp only [cell, avg, ← eq]
  exact Averaging.run_law (call := route D f j) (fun _ _ ↦ measurable_of_countable _)
    1 h (fun _ ↦ h) (plan Prod.mk) w

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def coins (n h N Q : Nat) :=
  (Position.draw Q).prod ((Averaging.draw 1 h).prod (Pool.tapes S n h N N))

instance (n h N Q : Nat) : IsProbabilityMeasure (coins S n h N Q) := by
  unfold coins
  infer_instance

theorem nike_prob (b : Bool) :
    (nike D).prob (hkr (Pool.tapes S n h N)) b = testH D S b :=
  compile_prob D Wave.key _ b

theorem se_prob (b : Bool) :
    (se D).prob (cpa (Pool.tapes S n h N)) b = testE D S b :=
  compile_prob D Wave.message _ b

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem testH_law (b : Bool) :
    (coins S n h N Q).real {x | runH D b x = true} = testH D S b :=
  run_law D _ Pool.Delivery.hkrAt (Wave.hRate S) (fun _ _ _ ↦ rfl) b

theorem testE_law (b : Bool) :
    (coins S n h N Q).real {x | runE D b x = true} = testE D S b :=
  run_law D _ Pool.Delivery.cpaAt (Wave.eRate S) (fun _ _ _ ↦ rfl) b

omit [Countable P.SK] [MeasurableSingletonClass P.SK] in
theorem outputGame_eq {e : P.SK ↪ IdealSecret.Bits n} (same : ∀ i, (F i).encode = e) :
    Wave.outputGame S.root e (Wave.publicSide S h N Q) (publicProgram F) = testOut F S :=
  Wave.outputGame_eq (diagonal F) S same

end Proofs.BeeKEM.Security.Linear

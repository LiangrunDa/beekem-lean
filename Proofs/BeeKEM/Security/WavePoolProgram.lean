module

public import Proofs.BeeKEM.Security.WavePoolAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Wave

open MeasureTheory Batch.Pool Batch.Path
open _root_.Proofs.BeeKEM.Security.Batch

abbrev Cells (P : Suite) (W : Type) (n h N Q : Nat) :=
  Fin Q → Fin Q → Bool → Pool.Delivery P W n h N

variable {P : Suite} {W Ω α : Type} {n h N Q : Nat} (D : Cells P W n h N Q)

def route (f : Pool.Delivery P W n h N → Bool × Fin h → α)
    (i j : Fin Q) (d : Bool × Fin h) : α :=
  if j = i then f (D i i true) d else f (D i j d.1) (true, d.2)

def call (f : Pool.Delivery P W n h N → Bool × Fin h → Bool → Ω → Bool)
    (i j : Fin Q) (b : Bool) (x : (Nat × Nat) × Ω) : Bool :=
  if i < j then false
  else Averaging.run 1 h (fun _ ↦ h) (plan Prod.mk) (route D f i j) b x

noncomputable def cell (p : Pool.Delivery P W n h N → Bool × Fin h → Bool → ℝ)
    (i j : Fin Q) : Bool → ℝ :=
  if i < j then fun _ ↦ 0 else avg (route D p i j) Prod.mk

theorem cell_before (p : Pool.Delivery P W n h N → Bool × Fin h → Bool → ℝ)
    {i j : Fin Q} (lt : j < i) :
    cell D p i j =
      pair h (average (fun l ↦ p (D i j true) (true, l)))
        (average (fun l ↦ p (D i j false) (true, l))) := by
  simp only [cell, ite_eq_right (not_lt_of_gt lt), pair_eq, route, ite_eq_right (ne_of_lt lt)]

theorem cell_last (p : Pool.Delivery P W n h N → Bool × Fin h → Bool → ℝ)
    (i : Fin Q) : cell D p i i = avg (p (D i i true)) Prod.mk := by
  have eq : route D p i i = p (D i i true) := funext fun d ↦ by simp [route]
  simp [cell, eq]

theorem cell_after (p : Pool.Delivery P W n h N → Bool × Fin h → Bool → ℝ)
    {i j : Fin Q} (gt : i < j) : cell D p i j = fun _ ↦ 0 := by
  simp [cell, gt]

theorem call_law [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Pool.Delivery P W n h N → Bool × Fin h → Bool → Ω → Bool)
    (p : Pool.Delivery P W n h N → Bool × Fin h → Bool → ℝ)
    (law : ∀ C d b, μ.real {x | f C d b x = true} = p C d b)
    (i j : Fin Q) (b : Bool) :
    ((Averaging.draw 1 h).prod μ).real {x | call D f i j b x = true} = cell D p i j b := by
  by_cases gt : i < j
  · simp [call, cell, gt]
  have eq : Averaging.primitiveProb μ (route D f i j) = route D p i j := by
    funext d w
    by_cases same : j = i
    · simp [Averaging.primitiveProb, route, same, law]
    · simp [Averaging.primitiveProb, route, same, law]
  simp only [call, cell, ite_eq_right gt, avg, ← eq]
  exact Averaging.run_law (call := route D f i j) (fun _ _ ↦ measurable_of_countable _)
    1 h (fun _ ↦ h) (plan Prod.mk) b

def runH := sample (call D Pool.Delivery.hkrAt)
def runE := sample (call D Pool.Delivery.cpaAt)

def runOut := select (fun i b (x : Root.Seed P n × Pool.Sim P W h N) ↦
  (D i i true).finalView (Root.display (D i i true).encode b x.1, x.2))

def runPublic (x : Nat × Root.Output P n × Pool.Sim P W h N) : Bool :=
  if hi : x.1 < Q then (D ⟨x.1, hi⟩ ⟨x.1, hi⟩ true).finalView x.2 else false

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def hRate (C : Pool.Delivery P W n h N) (d : Bool × Fin h) :=
  hkr (tapes S n h N) ((C.context d.1 d.2).nike true)

noncomputable def eRate (C : Pool.Delivery P W n h N) (d : Bool × Fin h) :=
  cpa (tapes S n h N) (C.context d.1 d.2).se

noncomputable def testH := board (cell D (hRate S))
noncomputable def testE := board (cell D (eRate S))
noncomputable def testOut := average (fun i ↦ (D i i true).output S)

noncomputable def coins (n h N Q : Nat) :=
  (Position.draw Q).prod ((Position.draw Q).prod
    ((Averaging.draw 1 h).prod (tapes S n h N N)))

instance (n h N Q : Nat) : IsProbabilityMeasure (coins S n h N Q) := by
  unfold coins
  infer_instance

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem testH_law (b : Bool) :
    (coins S n h N Q).real {x | runH D b x = true} = testH D S b :=
  sample_law _ (call D Pool.Delivery.hkrAt) (cell D (hRate S))
    (call_law D _ Pool.Delivery.hkrAt (hRate S) (fun _ _ _ ↦ rfl)) b

theorem testE_law (b : Bool) :
    (coins S n h N Q).real {x | runE D b x = true} = testE D S b :=
  sample_law _ (call D Pool.Delivery.cpaAt) (cell D (eRate S))
    (call_law D _ Pool.Delivery.cpaAt (eRate S) (fun _ _ _ ↦ rfl)) b

theorem testOut_law (b : Bool) :
    ((Position.draw Q).prod
      ((S.root.prod (IdealSecret.uniform n)).prod (simulation S h N))).real
      {x | runOut D b x = true} = testOut D S b := by
  apply select_law _ (fun i w (x : Root.Seed P n × Pool.Sim P W h N) ↦
    (D i i true).finalView (Root.display (D i i true).encode w x.1, x.2))
    (fun i ↦ (D i i true).output S) (fun _ _ ↦ measurable_of_countable _)
  intro i w
  have mp : MeasurePreserving (Root.display (D i i true).encode w)
      (S.root.prod (IdealSecret.uniform n)) (Root.outputLaw S.root (D i i true).encode w) :=
    ⟨measurable_of_countable _, rfl⟩
  let E := {y | (D i i true).finalView y = true}
  exact (mp.prod (MeasurePreserving.id (simulation S h N))).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

omit [Countable P.SK] [MeasurableSingletonClass P.SK] in
theorem testPublic_law {e : P.SK ↪ IdealSecret.Bits n}
    (same : ∀ i, (D i i true).encode = e) (b : Bool) :
    ((Position.draw Q).prod ((Root.outputLaw S.root e b).prod (simulation S h N))).real
      {x | runPublic D x = true} = testOut D S b := by
  let μ := (Root.outputLaw S.root e b).prod (simulation S h N)
  have : IsProbabilityMeasure μ := by unfold μ Root.outputLaw; infer_instance
  let f (i : Fin Q) (_ : Bool) := (D i i true).finalView
  let p (i : Fin Q) (_ : Bool) := (D i i true).output S b
  have law (i : Fin Q) (w : Bool) : μ.real {x | f i w x = true} = p i w := by
    simp only [μ, f, p, Pool.Delivery.output, same]
  have fixed (p₀ : Fin Q → Bool → ℝ) :
      average (fun i _ ↦ p₀ i b) b = average p₀ b := by
    unfold average
    rfl
  exact (select_law μ f p (fun _ _ ↦ measurable_of_countable _) law b).trans
    (fixed (fun i ↦ (D i i true).output S))

end Proofs.BeeKEM.Security.Wave

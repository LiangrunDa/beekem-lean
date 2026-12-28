module

public import Proofs.BeeKEM.Security.RawMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Raw.Machine

open MeasureTheory Averaging Finset
open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W B Ω : Type} {n h N Q : Nat} {D : Cells P W n h N Q}
    (V : Code D)

theorem compile_prob (f : Delivery P W n h N → Fin h → B) (H : B → Bool → ℝ) (b : Bool) :
    (compile D Prod.mk).prob (fun x ↦ H (f x.1 x.2)) b = (compile D f).prob H b := by
  unfold Sampler.prob Averaging.uniform
  congr 1
  refine sum_congr rfl fun j hj ↦ sum_congr rfl fun l _ ↦ ?_
  change j ∈ range Q at hj
  simp only [compile, dite_eq_left (mem_range.mp hj), Row.slot, row]
  split_ifs <;> rfl

theorem trial_law [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (call : Delivery P W n h N → Fin h → Bool → Ω → Bool)
    (f : Delivery P W n h N → Fin h → B) (H : B → Bool → ℝ)
    (law : ∀ C i b, μ.real {ω | call C i b ω = true} = H (f C i) b) (b : Bool) :
    ((draw Q h).prod μ).real {x | execute D x.1 (fun C i ↦ call C i b x.2) = true} =
      (compile D f).prob H b := by
  let g := fun a : Delivery P W n h N × Fin h ↦ call a.1 a.2
  have eq : primitiveProb μ g = fun x ↦ H (f x.1 x.2) := funext fun x ↦ funext (law x.1 x.2)
  rw [← compile_prob, ← eq]
  simp only [execute_eq]
  exact run_law (call := g) (fun _ _ ↦ measurable_of_countable _)
    Q h (fun _ ↦ h) (compile D Prod.mk).table b

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def keyGame (Q : Nat) (B : KeyCode P W n h N) (b : Bool) : ℝ :=
  ((draw Q h).prod (tapes S n h N N)).real {x | (keyTrial B b x).value = true}

noncomputable def encGame (Q : Nat) (B : EncCode P W n h N) (b : Bool) : ℝ :=
  ((draw Q h).prod (tapes S n h N N)).real {x | (encTrial B b x).value = true}

noncomputable def outGame (Q : Nat) (e : P.SK ↪ IdealSecret.Bits n)
    (B : OutCode P W n h N) :=
  Wave.outputGame S.root e (publicSide S n h N Q) (fun y x ↦ (B y x).value)

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem hk_law : keyGame S Q (hk V) = testH D S := by
  funext b
  simp only [keyGame, hk_value]
  exact trial_law _ (fun C i w (t : Tape P W n h N) ↦ (C.nike i).run w t)
    Delivery.nike (hkr (tapes S n h N)) (fun _ _ _ ↦ rfl) b

theorem se_law : encGame S Q (se V) = testE D S := by
  funext b
  simp only [encGame, se_value]
  exact trial_law _ (fun C i w (t : Tape P W n h N) ↦ (C.se i).run w t)
    Delivery.se (cpa (tapes S n h N)) (fun _ _ _ ↦ rfl) b

theorem out_law {e : P.SK ↪ IdealSecret.Bits n} (same : ∀ j b, (D j b).encode = e) :
    outGame S Q e (out V) = testOut D S := by
  simp only [outGame, out_value]
  exact outputGame_eq D S same

end Proofs.BeeKEM.Security.Raw.Machine

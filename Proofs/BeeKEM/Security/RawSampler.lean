module

public import Proofs.BeeKEM.Security.RawTwin
public import Proofs.BeeKEM.Security.AveragingLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Raw

open MeasureTheory Batch.Path IdealSecret Averaging Finset
open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W B : Type} {n h N Q : Nat} (D : Cells P W n h N Q)

theorem compile_congr (f : Delivery P W n h N → Fin h → B)
    {H E : B → Bool → ℝ} {b : Bool}
    (same : ∀ j d i, H (f (D j d) i) b = E (f (D j d) i) b) :
    (compile D f).prob H b = (compile D f).prob E b := by
  simp only [Sampler.prob, Averaging.uniform, compile]
  congr 1
  refine sum_congr rfl fun j hj ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [dite_eq_left (mem_range.mp hj), Row.slot, row]
  split_ifs <;> simp only [prob, same]

abbrev PublicTape (P : Suite) (W : Type) (n h N : Nat) :=
  (Nat × Nat) × Side P W n h N

def publicProgram : Wave.PublicProgram P n (PublicTape P W n h N) :=
  fun y x ↦ play Q h (fun _ ↦ h) (output D).table
    (fun t ↦ t.1.publicTest t.2 y x.2) x.1.1 x.1.2

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def publicSide (n h N Q : Nat) : Measure (PublicTape P W n h N) :=
  (draw Q h).prod (side S n h N)

instance (n h N Q : Nat) : IsProbabilityMeasure (publicSide S n h N Q) := by
  unfold publicSide
  infer_instance

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins] {e : P.SK ↪ Bits n}

theorem outputGame_eq (same : ∀ j d, (D j d).encode = e) :
    Wave.outputGame S.root e (publicSide S n h N Q) (publicProgram D) = testOut D S := by
  funext b
  let law := Root.outputLaw S.root e b
  have : IsProbabilityMeasure law := by unfold law Root.outputLaw; infer_instance
  have swap := (measurePreserving_prodAssoc (draw Q h) law (side S n h N)).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id (side S n h N))).comp
      ((measurePreserving_prodAssoc law (draw Q h) (side S n h N)).symm _))
  let call := fun (t : Delivery P W n h N × Fin h) (_ : Bool)
    (w : Root.Output P n × Side P W n h N) ↦ t.1.publicTest t.2 w.1 w.2
  let E := {x | Averaging.run Q h (fun _ ↦ h) (output D).table call b x = true}
  refine (swap.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).trans ?_
  refine (run_law (call := call) (μ := law.prod (side S n h N))
    (fun _ _ ↦ measurable_of_countable _) Q h (fun _ ↦ h) (output D).table b).trans ?_
  apply compile_congr D Prod.mk
  intro j d i
  change _ = Wave.outputGame S.root (D j d).encode (side S n h N) ((D j d).publicTest i) b
  rw [same]
  rfl

end Proofs.BeeKEM.Security.Raw

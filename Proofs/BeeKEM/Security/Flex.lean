module

public import Proofs.BeeKEM.Security.PoolPathLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Flex

open MeasureTheory
open _root_.Proofs.BeeKEM.Security.Batch

structure Delivery (P : Suite) (W : Type) (n h N : Nat) where
  fill : P.SK
  observe : (Fin N → P.PK) → W → P.PK → (Fin h → Version P) → (Fin h → P.DK) → Bool

abbrev Cells (P : Suite) (W : Type) (n h N Q : Nat) :=
  Fin Q → Bool → Delivery P W n h N

abbrev Sample (P : Suite) (W : Type) (n h N : Nat) :=
  Pool.Sample P W n h N × (Fin h → P.DK)

abbrev Private (P : Suite) (W : Type) (n h N : Nat) :=
  Pool.Private P W n h N × (Fin h → P.DK)

variable {P : Suite} {W : Type} {n h N : Nat}

def Delivery.run (D : Delivery P W n h N) (cut : Nat) (w : Sample P W n h N) : Bool :=
  let x := w.1
  D.observe x.2 x.1.1.2 x.1.1.1.1.1
    (Path.frames D.fill x.1.1.1.1.2 (Pool.place D.fill x.2 x.1.2) cut)
    (fun l ↦ if l.val < cut then w.2 l else P.share x.1.1.1.1.1 (x.1.2 l).1.2)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def samples (n h N : Nat) : Measure (Sample P W n h N) :=
  (Pool.samples S n h N).prod (Measure.pi fun _ : Fin h ↦ S.keys)

noncomputable def own (n h N : Nat) : Measure (Private P W n h N) :=
  (Pool.own S n h N).prod (Measure.pi fun _ : Fin h ↦ S.keys)

noncomputable abbrev tapes (n h N : Nat) :=
  Batch.law (P := P) (own S n h N) S.pairs S.keys S.coins

instance (n h N : Nat) : IsProbabilityMeasure (samples S n h N) := by
  unfold samples
  infer_instance

instance (n h N : Nat) : IsProbabilityMeasure (own S n h N) := by
  unfold own
  infer_instance

noncomputable def Delivery.prob (D : Delivery P W n h N) (cut : Nat) : ℝ :=
  (samples S n h N).real {x | D.run cut x = true}

end Proofs.BeeKEM.Security.Flex

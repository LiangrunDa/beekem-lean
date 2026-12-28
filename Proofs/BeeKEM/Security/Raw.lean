module

public import Proofs.BeeKEM.Security.PoolPathLaw
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace Proofs.BeeKEM.Security.Raw

open MeasureTheory IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch

structure Delivery (P : Suite) (W : Type) (n h N : Nat) where
  encode : P.SK ↪ Bits n
  fill : P.SK
  observe : (Fin N → P.PK) → W → (Fin h → Version P) → (Fin h → Bits n) → Bool

abbrev Cells (P : Suite) (W : Type) (n h N Q : Nat) :=
  Fin Q → Bool → Delivery P W n h N

abbrev Grid (P : Suite) (W : Type) (n h N Q : Nat) :=
  Fin Q → Cells P W n h N Q

abbrev Sample (P : Suite) (W : Type) (n h N : Nat) :=
  Pool.Sample P W n h N × (Fin h → Bits n)

abbrev Private (P : Suite) (W : Type) (n h N : Nat) :=
  Pool.Private P W n h N × (Fin h → Bits n)

variable {P : Suite} {W : Type} {n h N Q : Nat}

def twin (D : Grid P W n h N Q) : Cells P W n h N (Q*Q) :=
  fun l ↦ D (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2

def Delivery.Aligned (D : Delivery P W n h N) : Prop :=
  ∀ (l : Fin h) pool w vs us a b,
    (∀ r, (vs r).focus = (us r).focus) → (∀ r : Fin h, r < l → vs r = us r) →
    (∀ r, r ≠ l → a r = b r) →
    (D.observe pool w vs a = D.observe pool w vs b ∧
     D.observe pool w us a = D.observe pool w us b) ∨
    (D.observe pool w vs a = D.observe pool w us a ∧
     D.observe pool w vs b = D.observe pool w us b)

abbrev Aligned (D : Delivery P W n h N) := D.Aligned

def Delivery.run (D : Delivery P W n h N) (c : Nat) (w : Sample P W n h N) : Bool :=
  let x := w.1
  D.observe x.2 x.1.1.2
    (Path.frames D.fill x.1.1.1.1.2 (Pool.place D.fill x.2 x.1.2) c)
    (fun l ↦ if l.val < c then w.2 l else D.encode (x.1.2 l).1.2)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def samples (n h N : Nat) : Measure (Sample P W n h N) :=
  (Pool.samples S n h N).prod (Measure.pi fun _ : Fin h ↦ uniform n)

noncomputable def own (n h N : Nat) : Measure (Private P W n h N) :=
  (Pool.own S n h N).prod (Measure.pi fun _ : Fin h ↦ uniform n)

noncomputable abbrev tapes (n h N : Nat) :=
  Batch.law (P := P) (own S n h N) S.pairs S.keys S.coins

instance (n h N : Nat) : IsProbabilityMeasure (samples S n h N) := by
  unfold samples
  infer_instance

instance (n h N : Nat) : IsProbabilityMeasure (own S n h N) := by
  unfold own
  infer_instance

noncomputable def Delivery.prob (D : Delivery P W n h N) (c : Nat) : ℝ :=
  (samples S n h N).real {x | D.run c x = true}

end Proofs.BeeKEM.Security.Raw

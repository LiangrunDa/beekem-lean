module

public import Proofs.BeeKEM.Security.PathContext

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path

open MeasureTheory IdealSecret

variable {P : Suite} {W : Type} {h n : Nat}

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

structure Sources (P : Suite) (W : Type)
    [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] where
  root : Measure (Root.Origin P)
  side : Measure W
  pairs : Measure (Pair P)
  keys : Measure P.DK
  coins : Measure P.Coins
  root_prob : IsProbabilityMeasure root
  side_prob : IsProbabilityMeasure side
  pairs_prob : IsProbabilityMeasure pairs
  keys_prob : IsProbabilityMeasure keys
  coins_prob : IsProbabilityMeasure coins

attribute [instance] Sources.root_prob Sources.side_prob Sources.pairs_prob
  Sources.keys_prob Sources.coins_prob

namespace Sources

variable (S : Sources P W) (n : Nat) (width : Fin h → Nat)

noncomputable def block (r : Nat) : Measure (Block P r) :=
  (S.pairs.prod (Measure.pi fun _ : Fin r ↦ S.pairs)).prod
    ((Measure.pi fun _ : Fin r ↦ S.keys).prod (Measure.pi fun _ : Fin r ↦ S.coins))

instance (r : Nat) : IsProbabilityMeasure (S.block r) := by
  unfold block
  infer_instance

noncomputable def blocks : Measure (Blocks P width) :=
  Measure.pi fun i ↦ S.block (width i)

instance : IsProbabilityMeasure (S.blocks width) := by
  unfold blocks
  infer_instance

noncomputable def samples : Measure (Sample P W n width) :=
  ((S.root.prod (uniform n)).prod S.side).prod (S.blocks width)

instance : IsProbabilityMeasure (S.samples n width) := by
  unfold samples
  infer_instance

noncomputable abbrev tapes :=
  law (P := P) (S.samples n width) S.pairs S.keys S.coins

theorem refresh (i : Fin h) :
    MeasurePreserving (FiniteRefresh.refresh (X := fun j ↦ Block P (width j)) i)
      (S.tapes n width (width i)) (S.samples n width) :=
  FiniteRefresh.refresh_preserving (fun j ↦ S.block (width j))
    ((S.root.prod (uniform n)).prod S.side) i

end Sources

namespace Delivery

variable (D : Delivery P W n h) (width : Fin h → Nat) (S : Sources P W)

noncomputable def prob (k : Nat) (b : Bool) : ℝ :=
  (S.samples n width).real {x | D.run k b x = true}

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem stage (b : Bool) (i : Fin h) (real : Bool) :
    outcome (S.tapes n width) (D.context width b i) real real =
      D.prob width S (if real then i.val else i.val + 1) b := by
  let E := {x : Sample P W n width | D.run (if real then i.val else i.val + 1) b x = true}
  have pre : {t : Tape P (Sample P W n width) (width i) |
      (D.context width b i).accept real real t = true} =
      FiniteRefresh.refresh (X := fun j ↦ Block P (width j)) i ⁻¹' E := by
    ext t
    exact iff_of_eq (congrArg (· = true) (D.accept_eq width b i real t))
  exact (congrArg (S.tapes n width (width i)).real pre).trans
    ((S.refresh n width i).measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet)

theorem signed_step (b : Bool) (i : Fin h) :
    D.prob width S i.val b - D.prob width S (i.val + 1) b =
      (hkr (S.tapes n width) ((D.context width b i).nike true) true -
        hkr (S.tapes n width) ((D.context width b i).nike true) false) +
      (cpa (S.tapes n width) (D.context width b i).se true -
        cpa (S.tapes n width) (D.context width b i).se false) := by
  have l := D.stage width S b i true
  have r := D.stage width S b i false
  simp only [Bool.false_eq_true, ↓reduceIte] at l r
  rw [← l, ← r, hkr_eq, hkr_eq, cpa_eq, cpa_eq]
  ring

end Delivery
end Proofs.BeeKEM.Security.Batch.Path

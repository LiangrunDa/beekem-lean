module

public import Proofs.BeeKEM.Security.PathLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path.Delivery

open MeasureTheory IdealSecret

variable {P : Suite} {W : Type} {h n : Nat}

variable (D : Delivery P W n h) (width : Fin h → Nat)

abbrev Out (P : Suite) (W : Type) (n : Nat) {h : Nat} (width : Fin h → Nat) :=
  (Root.Output P n × W) × Blocks P width

def finalView (x : Out P W n width) : Bool :=
  D.observe x.1.2 x.1.1.1 x.1.1.2.1 (frames D.fill (x.1.1.2.1, D.fill) x.2 h) x.1.1.2.2

def out (b : Bool) (x : Sample P W n width) : Out P W n width :=
  ((Root.display D.encode b x.1.1, x.1.2), x.2)

theorem final_eq (b : Bool) (x : Sample P W n width) :
    D.run h b x = D.finalView width (D.out width b x) := by
  rw [run, frames_final]
  rfl

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P W)

noncomputable def output (b : Bool) : ℝ :=
  (((Root.outputLaw S.root D.encode b).prod S.side).prod (S.blocks width)).real
    {x | D.finalView width x = true}

noncomputable def outputGap : ℝ := |D.output width S true - D.output width S false|

variable [Countable P.PK] [Countable P.SK] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK]

theorem out_preserving (b : Bool) :
    MeasurePreserving (D.out width b) (S.samples n width)
      (((Root.outputLaw S.root D.encode b).prod S.side).prod (S.blocks width)) := by
  have mp : MeasurePreserving (Root.display D.encode b) (S.root.prod (uniform n))
      (Root.outputLaw S.root D.encode b) := ⟨measurable_of_countable _, rfl⟩
  exact (mp.prod (MeasurePreserving.id S.side)).prod (MeasurePreserving.id (S.blocks width))

variable [Countable W] [MeasurableSingletonClass W] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem last (b : Bool) : D.prob width S h b = D.output width S b := by
  let E := {x | D.finalView width x = true}
  have pre : {x : Sample P W n width | D.run h b x = true} = D.out width b ⁻¹' E := by
    ext x
    exact iff_of_eq (congrArg (· = true) (D.final_eq width b x))
  exact (congrArg (S.samples n width).real pre).trans
    ((D.out_preserving width S b).measureReal_preimage
      (Set.to_countable E).measurableSet.nullMeasurableSet)

theorem output_le {Ξ : Type} [MeasurableSpace Ξ] {γ : Measure Ξ}
    [IsProbabilityMeasure γ] {f g : Ξ → Root.Output P n}
    (hf : MeasurePreserving f γ (Root.outputLaw S.root D.encode true))
    (hg : MeasurePreserving g γ (Root.outputLaw S.root D.encode false)) :
    D.outputGap width S ≤ γ.real {x | f x ≠ g x} := by
  let E := {x | D.finalView width x = true}
  let bad := ({x | f x ≠ g x} ×ˢ (Set.univ : Set W)) ×ˢ (Set.univ : Set (Blocks P width))
  have mass : ((γ.prod S.side).prod (S.blocks width)).real bad = γ.real {x | f x ≠ g x} := by
    simp [bad, measureReal_def]
  rw [← mass]
  apply ReplayCoupling.measureReal_gap_le
    ((hf.prod (MeasurePreserving.id S.side)).prod (MeasurePreserving.id (S.blocks width)))
    ((hg.prod (MeasurePreserving.id S.side)).prod (MeasurePreserving.id (S.blocks width)))
    (Set.to_countable E).measurableSet (Set.to_countable E).measurableSet
  refine ae_of_all _ fun x outside ↦ ?_
  have eq : f x.1.1 = g x.1.1 := by
    by_contra ne
    exact outside ⟨⟨ne, trivial⟩, trivial⟩
  change ((f x.1.1, x.1.2), x.2) ∈ E ↔ ((g x.1.1, x.1.2), x.2) ∈ E
  rw [eq]

end Proofs.BeeKEM.Security.Batch.Path.Delivery

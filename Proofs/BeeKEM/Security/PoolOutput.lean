module

public import Proofs.BeeKEM.Security.PoolProjection

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Pool

open MeasureTheory IdealSecret

abbrev Sim (P : Suite) (W : Type) (h N : Nat) :=
  W × (Fin h → P.PK × Extra P N) × (Fin N → P.PK)

variable {P : Suite} {W : Type} {n h N : Nat}

def finishFrames (root : P.PK) (fill : P.SK) (s : Sim P W h N) (i : Fin h) :
    Version P :=
  let pk := if hi : i.val + 1 < h then (s.2.1 ⟨i.val + 1, hi⟩).1 else root
  (Public.mk (P := P) (s.2.1 i).1 s.2.2).pack pk
    (encrypt (P := P) (s.2.1 i).2.1 fill (s.2.1 i).2.2)

def sim (x : Sample P W n h N) : Sim P W h N :=
  (x.1.1.2, (fun j ↦ ((x.1.2 j).1.1, (x.1.2 j).2)), x.2)

theorem finishFrames_eq (fill : P.SK) (x : Sample P W n h N) :
    Path.frames fill x.1.1.1.1.2 (place fill x.2 x.1.2) h =
      finishFrames x.1.1.1.1.2.1 fill (sim x) := by
  funext j
  simp only [Path.frames, ite_eq_left j.isLt, Path.parent, finishFrames]
  split <;> rfl

namespace Delivery

variable (D : Delivery P W n h N)

def finalView (x : Root.Output P n × Sim P W h N) : Bool :=
  D.observe x.2.2.2 x.2.1 x.1.1 x.1.2.1 (finishFrames x.1.2.1 D.fill x.2) x.1.2.2

def out (b : Bool) (x : Sample P W n h N) : Root.Output P n × Sim P W h N :=
  (Root.display D.encode b x.1.1.1, sim x)

theorem final_eq (b : Bool) (x : Sample P W n h N) :
    D.run h b x = D.finalView (D.out b x) := by
  exact congrArg ((D.fixed x.2).inspect b x.1.1) (finishFrames_eq D.fill x)

end Delivery

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Path.Sources P W)

noncomputable def simulation (h N : Nat) : Measure (Sim P W h N) :=
  S.side.prod ((Measure.pi fun _ : Fin h ↦ (S.pairs.map Prod.fst).prod
    (extras (P := P) S.keys S.coins N)).prod (pool S N))

instance (h N : Nat) : IsProbabilityMeasure (simulation S h N) := by
  unfold simulation
  infer_instance

namespace Delivery

variable (D : Delivery P W n h N)

noncomputable def output (b : Bool) : ℝ :=
  ((Root.outputLaw S.root D.encode b).prod (simulation S h N)).real {x | D.finalView x = true}

noncomputable def outputGap : ℝ := |D.output S true - D.output S false|

variable [Countable P.PK] [Countable P.SK] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK]

theorem out_preserving (b : Bool) :
    MeasurePreserving (D.out b) (samples S n h N)
      ((Root.outputLaw S.root D.encode b).prod (simulation S h N)) := by
  have mp : MeasurePreserving (Root.display D.encode b) (S.root.prod (uniform n))
      (Root.outputLaw S.root D.encode b) := ⟨measurable_of_countable _, rfl⟩
  have pk : MeasurePreserving Prod.fst S.pairs (S.pairs.map Prod.fst) := ⟨measurable_fst, rfl⟩
  let locals := Measure.pi fun _ : Fin h ↦ localLaw S N
  have strip := measurePreserving_pi (fun _ : Fin h ↦ localLaw S N)
    (fun _ ↦ (S.pairs.map Prod.fst).prod (extras (P := P) S.keys S.coins N))
    (f := fun _ (t : Local P N) ↦ (t.1.1, t.2))
    (fun _ ↦ pk.prod (MeasurePreserving.id _))
  have group := (measurePreserving_prodAssoc (S.root.prod (uniform n)) S.side
      (locals.prod (pool S N))).comp
    (measurePreserving_prodAssoc ((S.root.prod (uniform n)).prod S.side) locals (pool S N))
  exact (mp.prod ((MeasurePreserving.id S.side).prod
    (strip.prod (MeasurePreserving.id (pool S N))))).comp group

variable [Countable W] [MeasurableSingletonClass W] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem last (b : Bool) : D.prob S h b = D.output S b := by
  let E := {x | D.finalView x = true}
  have pre : {x : Sample P W n h N | D.run h b x = true} = D.out b ⁻¹' E := by
    ext x
    exact iff_of_eq (congrArg (· = true) (D.final_eq b x))
  exact (congrArg (samples S n h N).real pre).trans
    ((D.out_preserving S b).measureReal_preimage
      (Set.to_countable E).measurableSet.nullMeasurableSet)

omit [Countable P.SK] [MeasurableSingletonClass P.SK] in
theorem output_le {Ξ : Type} [MeasurableSpace Ξ] {γ : Measure Ξ} [IsProbabilityMeasure γ]
    {f g : Ξ → Root.Output P n}
    (hf : MeasurePreserving f γ (Root.outputLaw S.root D.encode true))
    (hg : MeasurePreserving g γ (Root.outputLaw S.root D.encode false)) :
    D.outputGap S ≤ γ.real {x | f x ≠ g x} := by
  let E := {x | D.finalView x = true}
  let event := {x | f x ≠ g x} ×ˢ (Set.univ : Set (Sim P W h N))
  have mass : (γ.prod (simulation S h N)).real event = γ.real {x | f x ≠ g x} := by
    simp [event, measureReal_def]
  rw [← mass]
  apply ReplayCoupling.measureReal_gap_le (hf.prod (MeasurePreserving.id (simulation S h N)))
    (hg.prod (MeasurePreserving.id (simulation S h N))) (Set.to_countable E).measurableSet
    (Set.to_countable E).measurableSet
  refine ae_of_all _ fun x outside ↦ ?_
  have eq : f x.1 = g x.1 := by
    by_contra ne
    exact outside ⟨ne, trivial⟩
  change (f x.1, x.2) ∈ E ↔ (g x.1, x.2) ∈ E
  rw [eq]

end Delivery
end Proofs.BeeKEM.Security.Batch.Pool

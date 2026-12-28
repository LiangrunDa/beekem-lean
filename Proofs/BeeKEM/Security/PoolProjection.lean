module

public import Proofs.BeeKEM.Security.PoolPathLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Pool

open MeasureTheory IdealSecret

abbrev Layer (P : Suite) (N : Nat) := Pair P × (Fin N → P.Coins)

abbrev Input (P : Suite) (W : Type) (h N : Nat) :=
  ((Root.Origin P × W) × (Fin h → Layer P N)) × (Fin N → P.PK)

variable {P : Suite} {W : Type} {n h N : Nat}

def project (x : Sample P W n h N) : Input P W h N × Bits n :=
  ((((x.1.1.1.1, x.1.1.2), fun i ↦ ((x.1.2 i).1, (x.1.2 i).2.2)), x.2), x.1.1.1.2)

def layers (x : Input P W h N) : Path.Layers P (width h N) :=
  fun i ↦ (((x.1.2 i).1, x.2), (x.1.2 i).2)

def versions (x : Input P W h N) : Fin h → Version P :=
  Path.versions x.1.1.1.2 (layers x)

namespace Delivery

variable (D : Delivery P W n h N)

def actual (x : Input P W h N) (v : Bits n) : Bool :=
  D.observe x.2 x.1.1.2 x.1.1.1.1 x.1.1.1.2.1 (versions x) v

def endpoint (b : Bool) (x : Input P W h N × Bits n) : Bool :=
  D.actual x.1 (Root.candidate D.encode b (x.1.1.1.1, x.2))

theorem actual_eq (b : Bool) (x : Sample P W n h N) :
    D.run 0 b x = D.endpoint b (project x) := by
  rw [run, Path.Delivery.run, Path.frames_zero]
  rfl

end Delivery

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Path.Sources P W)

noncomputable def layer (N : Nat) : Measure (Layer P N) :=
  S.pairs.prod (Measure.pi fun _ : Fin N ↦ S.coins)

instance (N : Nat) : IsProbabilityMeasure (layer S N) := by
  unfold layer
  infer_instance

noncomputable def inputs (h N : Nat) : Measure (Input P W h N) :=
  ((S.root.prod S.side).prod (Measure.pi fun _ : Fin h ↦ layer S N)).prod (pool S N)

instance (h N : Nat) : IsProbabilityMeasure (inputs S h N) := by
  unfold inputs
  infer_instance

theorem project_preserving (n h N : Nat) :
    MeasurePreserving project (samples S n h N) ((inputs S h N).prod (uniform n)) := by
  let l := Measure.pi fun _ : Fin h ↦ layer S N
  have strip : MeasurePreserving (fun t : Local P N ↦ (t.1, t.2.2))
      (localLaw S N) (layer S N) :=
    (MeasurePreserving.id S.pairs).prod measurePreserving_snd
  have paths : MeasurePreserving (fun x : Fin h → Local P N ↦ fun i ↦ ((x i).1, (x i).2.2))
      (Measure.pi fun _ : Fin h ↦ localLaw S N) l :=
    measurePreserving_pi (fun _ : Fin h ↦ localLaw S N) (fun _ ↦ layer S N)
      (f := fun _ (t : Local P N) ↦ (t.1, t.2.2)) (fun _ ↦ strip)
  have move := (Path.Sources.exchange (S.root.prod S.side) (uniform n) l).comp
    ((Path.Sources.exchange S.root (uniform n) S.side).prod paths)
  exact (Path.Sources.exchange ((S.root.prod S.side).prod l) (uniform n) (pool S N)).comp
    (move.prod (MeasurePreserving.id (pool S N)))

namespace Delivery

variable (D : Delivery P W n h N)

noncomputable def acceptance (b : Bool) : ℝ :=
  ((inputs S h N).prod (uniform n)).real {x | D.endpoint b x = true}

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.Coins]

theorem first_eq (b : Bool) : D.prob S 0 b = D.acceptance S b := by
  let E := {x | D.endpoint b x = true}
  have pre : {x : Sample P W n h N | D.run 0 b x = true} = project ⁻¹' E := by
    ext x
    exact iff_of_eq (congrArg (· = true) (D.actual_eq b x))
  exact (congrArg (samples S n h N).real pre).trans
    ((project_preserving S n h N).measureReal_preimage
      (Set.to_countable E).measurableSet.nullMeasurableSet)

end Delivery
end Proofs.BeeKEM.Security.Batch.Pool

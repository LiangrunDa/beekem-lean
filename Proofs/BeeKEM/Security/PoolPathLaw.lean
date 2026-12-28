module

public import Proofs.BeeKEM.Security.PoolPath
public import Proofs.BeeKEM.Security.PathProjection

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Pool

open MeasureTheory IdealSecret

variable {P : Suite} {W : Type} {n h N : Nat}
    [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Path.Sources P W)

noncomputable def pool (N : Nat) : Measure (Fin N → P.PK) :=
  Measure.pi fun _ : Fin N ↦ S.pairs.map Prod.fst

noncomputable def localLaw (N : Nat) : Measure (Local P N) :=
  S.pairs.prod (extras (P := P) S.keys S.coins N)

noncomputable def own (n h N : Nat) : Measure (Private P W n h N) :=
  ((S.root.prod (uniform n)).prod S.side).prod (Measure.pi fun _ : Fin h ↦ localLaw S N)

noncomputable def samples (n h N : Nat) : Measure (Sample P W n h N) :=
  (own S n h N).prod (pool S N)

noncomputable abbrev tapes (n h N : Nat) :=
  law (P := P) (own S n h N) S.pairs S.keys S.coins

instance (N : Nat) : IsProbabilityMeasure (pool S N) := by
  unfold pool
  infer_instance

instance (N : Nat) : IsProbabilityMeasure (localLaw S N) := by
  unfold localLaw
  infer_instance

instance (n h N : Nat) : IsProbabilityMeasure (own S n h N) := by
  unfold own
  infer_instance

instance (n h N : Nat) : IsProbabilityMeasure (samples S n h N) := by
  unfold samples
  infer_instance

theorem separate_peers (N : Nat) :
    MeasurePreserving (fun t : Path.Block P N ↦ ((t.1.1, t.2), fun j ↦ (t.1.2 j).1))
      (S.block N) ((localLaw S N).prod (pool S N)) := by
  have peers := measurePreserving_pi (fun _ : Fin N ↦ S.pairs)
    (fun _ ↦ S.pairs.map Prod.fst) (f := fun _ ↦ Prod.fst)
    (fun _ ↦ ⟨measurable_fst, rfl⟩)
  exact ((MeasurePreserving.id (localLaw S N)).prod peers).comp
    (Path.Sources.exchange S.pairs (Measure.pi fun _ : Fin N ↦ S.pairs)
      (extras (P := P) S.keys S.coins N))

theorem refresh_preserving (n N : Nat) (i : Fin h) :
    MeasurePreserving (refresh i) (tapes S n h N N) (samples S n h N) := by
  have pre := (MeasurePreserving.id (own S n h N)).prod (separate_peers S N)
  have rearrange := (measurePreserving_prodAssoc (own S n h N) (localLaw S N) (pool S N)).symm _
  have changeOne := FiniteRefresh.refresh_preserving (fun _ : Fin h ↦ localLaw S N)
    ((S.root.prod (uniform n)).prod S.side) i
  exact (changeOne.prod (MeasurePreserving.id (pool S N))).comp (rearrange.comp pre)

namespace Delivery

variable (D : Delivery P W n h N)

noncomputable def prob (k : Nat) (b : Bool) : ℝ :=
  (samples S n h N).real {x | D.run k b x = true}

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem stage (b : Bool) (i : Fin h) (real : Bool) :
    outcome (tapes S n h N) (D.context b i) real real =
      D.prob S (if real then i.val else i.val + 1) b := by
  let E := {x : Sample P W n h N | D.run (if real then i.val else i.val + 1) b x = true}
  have pre : {t : Tape P (Private P W n h N) N | (D.context b i).accept real real t = true} =
      refresh i ⁻¹' E := by
    ext t
    exact iff_of_eq (congrArg (· = true) (D.accept_eq b i real t))
  exact (congrArg (tapes S n h N N).real pre).trans
    ((refresh_preserving S n N i).measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet)

theorem signed_step (b : Bool) (i : Fin h) :
    D.prob S i.val b - D.prob S (i.val + 1) b =
      (hkr (tapes S n h N) ((D.context b i).nike true) true -
        hkr (tapes S n h N) ((D.context b i).nike true) false) +
      (cpa (tapes S n h N) (D.context b i).se true -
        cpa (tapes S n h N) (D.context b i).se false) := by
  have l := D.stage S b i true
  have r := D.stage S b i false
  simp only [Bool.false_eq_true, ↓reduceIte] at l r
  rw [← l, ← r, hkr_eq, hkr_eq, cpa_eq, cpa_eq]
  ring

end Delivery
end Proofs.BeeKEM.Security.Batch.Pool

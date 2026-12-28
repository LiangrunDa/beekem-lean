module

public import Proofs.BeeKEM.Security.LinearPoolFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Export

open MeasureTheory Batch.Path IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W : Type} {n h N : Nat} (D : Pool.Delivery P W n h N)

def candidate (enc : P.DK → Bits n) (b : Bool) (s : Root.Seed P n) : Bits n :=
  if b then enc (P.share s.1.1 s.1.2.2) else s.2

def derived (enc : P.DK → Bits n) (b : Bool) (x : Pool.Sample P W n h N) : Bool :=
  D.observe x.2 x.1.1.2 x.1.1.1.1.1 x.1.1.1.1.2.1
    (frames D.fill x.1.1.1.1.2 (Pool.place D.fill x.2 x.1.2) h)
    (candidate enc b x.1.1.1)

abbrev Input (P : Suite) (W : Type) (n h N : Nat) :=
  Root.Seed P n × Pool.Sim P W h N

def project (x : Pool.Sample P W n h N) : Input P W n h N :=
  (x.1.1.1, Pool.sim x)

def inspect (enc : P.DK → Bits n) (b : Bool) (x : Input P W n h N) : Bool :=
  D.finalView ((x.1.1.1, x.1.1.2.1, candidate enc b x.1), x.2)

theorem derived_eq (enc : P.DK → Bits n) (b : Bool) (x : Pool.Sample P W n h N) :
    derived D enc b x = inspect D enc b (project x) := by
  rw [derived, Pool.finishFrames_eq]
  rfl

def test (enc : P.DK → Bits n) : HKR P (Pool.Sim P W h N) where
  count := 1
  finish side pub _ keys := D.finalView ((pub.peer 0, pub.focus, enc (keys 0)), side)

def external (enc : P.DK → Bits n) (x : Batch.Tape P (Pool.Sim P W h N) 1) :
    Input P W n h N :=
  ((((x.2.1.2 0).1, x.2.1.1), enc (x.2.2.1 0)), x.1)

theorem test_eq (enc : P.DK → Bits n) (b : Bool) (x : Batch.Tape P (Pool.Sim P W h N) 1) :
    (test D enc).run b x = inspect D enc b (external enc x) := by
  cases b <;> rfl

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def derivedProb (enc : P.DK → Bits n) (b : Bool) : ℝ :=
  (Pool.samples S n h N).real {x | derived D enc b x = true}

noncomputable abbrev tapes (h N : Nat) :=
  Batch.law (P := P) (Pool.simulation S h N) S.pairs S.keys S.coins

theorem project_preserving (n h N : Nat) :
    MeasurePreserving project (Pool.samples S n h N)
      ((S.root.prod (uniform n)).prod (Pool.simulation S h N)) := by
  have pk : MeasurePreserving Prod.fst S.pairs (S.pairs.map Prod.fst) := ⟨measurable_fst, rfl⟩
  let locals := Measure.pi fun _ : Fin h ↦ Pool.localLaw S N
  have strip := measurePreserving_pi (fun _ : Fin h ↦ Pool.localLaw S N)
    (fun _ ↦ (S.pairs.map Prod.fst).prod (Pool.extras (P := P) S.keys S.coins N))
    (f := fun _ (t : Pool.Local P N) ↦ (t.1.1, t.2))
    (fun _ ↦ pk.prod (MeasurePreserving.id _))
  have group := (measurePreserving_prodAssoc (S.root.prod (uniform n)) S.side
      (locals.prod (Pool.pool S N))).comp
    (measurePreserving_prodAssoc ((S.root.prod (uniform n)).prod S.side) locals (Pool.pool S N))
  exact ((MeasurePreserving.id (S.root.prod (uniform n))).prod
    ((MeasurePreserving.id S.side).prod (strip.prod (MeasurePreserving.id (Pool.pool S N))))).comp
      group

variable (enc : P.DK → Bits n)
    (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (law : MeasurePreserving enc S.keys (uniform n))

include root law in
theorem external_preserving (h N : Nat) :
    MeasurePreserving (external enc) (tapes S h N 1)
      ((S.root.prod (uniform n)).prod (Pool.simulation S h N)) := by
  rw [root]
  have pk : MeasurePreserving Prod.fst S.pairs (S.pairs.map Prod.fst) := ⟨measurable_fst, rfl⟩
  have peer := pk.comp (measurePreserving_eval (fun _ : Fin 1 ↦ S.pairs) 0)
  have origin := (peer.prod (MeasurePreserving.id S.pairs)).comp Measure.measurePreserving_swap
  have key := law.comp (measurePreserving_eval (fun _ : Fin 1 ↦ S.keys) 0)
  have bits := key.comp (measurePreserving_fst (ν := Measure.pi fun _ : Fin 1 ↦ S.coins))
  exact ((origin.prod bits).prod (MeasurePreserving.id (Pool.simulation S h N))).comp
    Measure.measurePreserving_swap

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

include root law in
theorem derivedProb_eq (b : Bool) :
    derivedProb D S enc b = hkr (tapes S h N) (test D enc) b := by
  let E := {x | inspect D enc b x = true}
  have meas := (Set.to_countable E).measurableSet.nullMeasurableSet
    (μ := (S.root.prod (uniform n)).prod (Pool.simulation S h N))
  have left : {x | derived D enc b x = true} = project ⁻¹' E := by
    ext x
    exact iff_of_eq (congrArg (· = true) (derived_eq D enc b x))
  have right : {x | (test D enc).run b x = true} = external enc ⁻¹' E := by
    ext x
    exact iff_of_eq (congrArg (· = true) (test_eq D enc b x))
  rw [derivedProb, hkr, left, right]
  exact ((project_preserving S n h N).measureReal_preimage meas).trans
    ((external_preserving S enc root law h N).measureReal_preimage meas).symm

end Proofs.BeeKEM.Security.Export

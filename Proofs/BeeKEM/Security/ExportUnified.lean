module

public import Proofs.BeeKEM.Security.ExportFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Export.Unified

open MeasureTheory Batch.Path IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W : Type} {n h N : Nat} (D : Pool.Delivery P W n h N)
    (enc : P.DK → Bits n)

abbrev Raw (P : Suite) (W : Type) (n h N : Nat) :=
  Batch.Tape P (Pool.Private P W n h N) (N+1)

def side (s : Pool.Private P W n h N) (y : Public P (N+1)) : Pool.Sim P W h N :=
  Pool.sim (s, fun i ↦ y.peer i.succ)

def test : HKR P (Pool.Private P W n h N) where
  count := N+1
  finish s y _ keys := D.finalView ((y.peer 0, y.focus, enc (keys 0)), side s y)

def input (x : Raw P W n h N) : Input P W n h N :=
  ((((x.2.1.2 0).1, x.2.1.1), enc (x.2.2.1 0)), side x.1 (view x))

theorem test_eq (b : Bool) (x : Raw P W n h N) :
    (test D enc).run b x = inspect D enc b (input enc x) := by
  cases b <;> rfl

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

theorem split_peers (N : Nat) :
    MeasurePreserving (fun f : Fin (N+1) → Pair P ↦ ((f 0).1, fun j : Fin N ↦ (f j.succ).1))
      (Measure.pi (fun _ : Fin (N+1) ↦ S.pairs)) ((S.pairs.map Prod.fst).prod (Pool.pool S N)) := by
  have pk : MeasurePreserving Prod.fst S.pairs (S.pairs.map Prod.fst) := ⟨measurable_fst, rfl⟩
  have allPK := measurePreserving_pi (fun _ : Fin (N+1) ↦ S.pairs)
    (fun _ ↦ S.pairs.map Prod.fst) (fun _ ↦ pk)
  have sep := measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) ↦ S.pairs.map Prod.fst) 0
  exact sep.comp allPK

variable (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (law : MeasurePreserving enc S.keys (uniform n))

include root in
theorem split_origin (N : Nat) :
    MeasurePreserving (fun x : Pair P × (Fin (N+1) → Pair P) ↦
      (fun j : Fin N ↦ (x.2 j.succ).1, (x.2 0).1, x.1))
      (S.pairs.prod (Measure.pi fun _ : Fin (N+1) ↦ S.pairs)) ((Pool.pool S N).prod S.root) := by
  rw [root]
  have peers := (MeasurePreserving.id S.pairs).prod (split_peers S N)
  have group := ((measurePreserving_prodAssoc S.pairs (S.pairs.map Prod.fst)
    (Pool.pool S N)).symm _).comp peers
  exact ((MeasurePreserving.id (Pool.pool S N)).prod Measure.measurePreserving_swap).comp
    (Measure.measurePreserving_swap.comp group)

include root law in
theorem input_preserving (h N : Nat) :
    MeasurePreserving (input enc) (Pool.tapes S n h N (N+1))
      ((S.root.prod (uniform n)).prod (Pool.simulation S h N)) := by
  have key := law.comp (measurePreserving_eval (fun _ : Fin (N+1) ↦ S.keys) 0)
  have bits := key.comp (measurePreserving_fst (ν := Measure.pi fun _ : Fin (N+1) ↦ S.coins))
  have pair := (measurePreserving_prodAssoc (Pool.pool S N) S.root (uniform n)).comp
    ((split_origin S root N).prod bits)
  have group := ((measurePreserving_prodAssoc (Pool.own S n h N)
    (Pool.pool S N) (S.root.prod (uniform n))).symm _).comp
    ((MeasurePreserving.id (Pool.own S n h N)).prod pair)
  have sides := measurePreserving_snd.comp (project_preserving S n h N)
  exact ((MeasurePreserving.id (S.root.prod (uniform n))).prod sides).comp
    (Measure.measurePreserving_swap.comp group)

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

include root law in
theorem test_prob (b : Bool) :
    hkr (Pool.tapes S n h N) (test D enc) b = hkr (tapes S h N) (Export.test D enc) b := by
  let E := {x | inspect D enc b x = true}
  have meas := (Set.to_countable E).measurableSet.nullMeasurableSet
    (μ := (S.root.prod (uniform n)).prod (Pool.simulation S h N))
  have left : {x | (test D enc).run b x = true} = input enc ⁻¹' E := by
    ext x
    exact iff_of_eq (congrArg (· = true) (test_eq D enc b x))
  have right : {x | (Export.test D enc).run b x = true} = external enc ⁻¹' E := by
    ext x
    exact iff_of_eq (congrArg (· = true) (Export.test_eq D enc b x))
  rw [hkr, hkr, left, right]
  exact ((input_preserving enc S root law h N).measureReal_preimage meas).trans
    ((external_preserving S enc root law h N).measureReal_preimage meas).symm

end Proofs.BeeKEM.Security.Export.Unified

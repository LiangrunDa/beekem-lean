module

public import Proofs.BeeKEM.Security.FlexProgram
public import Proofs.BeeKEM.Security.PoolRefresh

@[expose] public section

namespace Proofs.BeeKEM.Security.Flex

open MeasureTheory IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch
open Batch.Path.Sources (exchange)

variable {P : Suite} {W : Type} {h : Nat}
    [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

theorem refresh_preserving (n N : Nat) (i : Fin h) :
    MeasurePreserving (refresh i) (tapes S n h N N) (samples S n h N) := by
  let keys := Measure.pi fun _ : Fin h ↦ S.keys
  exact ((Pool.refresh_preserving S n N i).prod (MeasurePreserving.id keys)).comp
    (exchange (Pool.own S n h N) keys (S.block N))

theorem split_register (N : Nat) :
    MeasurePreserving (fun x : Pair P × (Fin (N+1) → Pair P) ↦
      ((x.2 0).1, x.1, tail x.2))
      (S.pairs.prod (Measure.pi fun _ : Fin (N+1) ↦ S.pairs))
      ((S.pairs.map Prod.fst).prod (S.pairs.prod (Measure.pi fun _ : Fin N ↦ S.pairs))) := by
  let peers := Measure.pi fun _ : Fin N ↦ S.pairs
  have pk : MeasurePreserving Prod.fst S.pairs (S.pairs.map Prod.fst) := ⟨measurable_fst, rfl⟩
  have sep := measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) ↦ S.pairs) 0
  have group := ((measurePreserving_prodAssoc S.pairs S.pairs peers).symm _).comp
    ((MeasurePreserving.id S.pairs).prod sep)
  have pair := (pk.prod (MeasurePreserving.id S.pairs)).comp Measure.measurePreserving_swap
  exact (measurePreserving_prodAssoc (S.pairs.map Prod.fst) S.pairs peers).comp
    ((pair.prod (MeasurePreserving.id peers)).comp group)

theorem split_extra (N : Nat) :
    MeasurePreserving (fun x : Pool.Extra P (N+1) ↦ (x.1 0, tail x.1, tail x.2))
      (Pool.extras (P := P) S.keys S.coins (N+1))
      (S.keys.prod (Pool.extras (P := P) S.keys S.coins N)) := by
  have keys := measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) ↦ S.keys) 0
  have coins := measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) ↦ S.coins) 0
  exact (measurePreserving_prodAssoc S.keys (Measure.pi fun _ : Fin N ↦ S.keys)
    (Measure.pi fun _ : Fin N ↦ S.coins)).comp (keys.prod (measurePreserving_snd.comp coins))

theorem split_block (N : Nat) :
    MeasurePreserving (fun x : Path.Block P (N+1) ↦
      (((x.1.2 0).1, x.2.1 0), (x.1.1, tail x.1.2), tail x.2.1, tail x.2.2))
      (S.block (N+1)) (((S.pairs.map Prod.fst).prod S.keys).prod (S.block N)) :=
  (Pool.regroup (S.pairs.map Prod.fst) (S.pairs.prod (Measure.pi fun _ : Fin N ↦ S.pairs))
    S.keys (Pool.extras (P := P) S.keys S.coins N)).comp
      ((split_register S N).prod (split_extra S N))

private theorem carry {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {a : Measure A} {b : Measure B} [SFinite a] [SFinite b] {f : A × B → A}
    (mp : MeasurePreserving f (a.prod b) a) (c : Measure C) [SFinite c] :
    MeasurePreserving (fun x : (A × C) × B ↦ (f (x.1.1, x.2), x.1.2))
      ((a.prod c).prod b) (a.prod c) :=
  (mp.prod (MeasurePreserving.id c)).comp (exchange a c b)

variable (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include root in
theorem setAux_preserving (n h N : Nat) :
    MeasurePreserving (fun x ↦ setAux x.1 x.2)
      ((Pool.own S n h N).prod (S.pairs.map Prod.fst)) (Pool.own S n h N) := by
  have aux : MeasurePreserving (fun x : Root.Origin P × P.PK ↦ (x.2, x.1.2))
      (S.root.prod (S.pairs.map Prod.fst)) S.root := by
    rw [root]
    exact ((MeasurePreserving.id (S.pairs.map Prod.fst)).prod measurePreserving_snd).comp
      Measure.measurePreserving_swap
  exact carry (carry (carry aux (uniform n)) S.side)
    (Measure.pi fun _ : Fin h ↦ Pool.localLaw S N)

include root in
theorem adapt_preserving (n N : Nat) (i : Fin h) :
    MeasurePreserving (fun x ↦ adapt i x.1 x.2.1 x.2.2)
      ((own S n h N).prod ((S.pairs.map Prod.fst).prod S.keys)) (own S n h N) :=
  ((setAux_preserving S root n h N).prod
    (FiniteRefresh.preserving (fun _ : Fin h ↦ S.keys) i)).comp
      (Pool.regroup (Pool.own S n h N) (Measure.pi fun _ : Fin h ↦ S.keys)
        (S.pairs.map Prod.fst) S.keys)

include root in
theorem shrink_preserving (n N : Nat) (i : Fin h) :
    MeasurePreserving (shrink i) (tapes S n h N (N+1)) (tapes S n h N N) := by
  have split := (MeasurePreserving.id (own S n h N)).prod (split_block S N)
  have group := ((measurePreserving_prodAssoc (own S n h N)
    ((S.pairs.map Prod.fst).prod S.keys) (S.block N)).symm _).comp split
  exact ((adapt_preserving S root n N i).prod (MeasurePreserving.id (S.block N))).comp group

end Proofs.BeeKEM.Security.Flex

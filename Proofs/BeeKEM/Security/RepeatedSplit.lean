module

public import Proofs.BeeKEM.Security.RepeatedSources

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

abbrev Fresh (P : Suite) {q : Nat} (i : Slot q) :=
  (Batch.Pair P × Row P i) × (Earlier i → Batch.Pair P)

abbrev Sample (P : Suite) {q : Nat} (i : Slot q) := Input P (Draw P q) (width i)

def restore (K : Keys P) (p : P.PK) : Batch.Pair P := (p, K.sk p)

def splitAt (K : Keys P) (i : Slot q) (x : Sample P i) : Draw P q × Fresh P i :=
  (x.1.2, ((x.2 0).1.1, x.1.1, (x.2 0).2, x.2 1), fun j ↦ restore K ((x.2 0).1.2 j))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

noncomputable def freshLaw (i : Slot q) : Measure (Fresh P i) :=
  (S.pairs.prod (rowLaw S i)).prod (Measure.pi fun _ : Earlier i ↦ S.pairs)

instance (i : Slot q) : IsProbabilityMeasure (freshLaw S i) := by unfold freshLaw; infer_instance

theorem interchange {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (a : Measure A) (b : Measure B) (c : Measure C) [SFinite a] [SFinite b] [SFinite c] :
    MeasurePreserving (fun z : A × B × C ↦ (z.2.1, z.1, z.2.2))
      (a.prod (b.prod c)) (b.prod (a.prod c)) :=
  (measurePreserving_prodAssoc b a c).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id c)).comp
      ((measurePreserving_prodAssoc a b c).symm _))

variable {K : Keys P} [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem restore_preserving (v : Two.Consistent S K) :
    MeasurePreserving (restore K) (S.pairs.map Prod.fst) S.pairs := by
  have h : Measurable (restore K) := measurable_of_countable _
  refine ⟨h, ?_⟩
  rw [Measure.map_map h measurable_fst]
  have eq : restore K ∘ Prod.fst =ᵐ[S.pairs] id := v.pair.mono fun _ m ↦ Prod.ext rfl m
  exact (Measure.map_congr eq).trans Measure.map_id

theorem collect_preserving (v : Two.Consistent S K) (i : Slot q) :
    MeasurePreserving (fun z : Batch.Root.Origin P × Layer P (i.val+1) × Layer P 1 ↦
      ((z.2.1.1.1, z.1, z.2.1.2, z.2.2), fun j ↦ restore K (z.2.1.1.2 j)))
      (S.root.prod ((S.layer (i.val+1)).prod (S.layer 1))) (freshLaw S i) := by
  let b := Measure.pi fun _ : Earlier i ↦ S.pairs.map Prod.fst
  let c := Measure.pi fun _ : Earlier i ↦ S.coins
  let d := S.layer 1
  have lift := measurePreserving_pi (fun _ : Earlier i ↦ S.pairs.map Prod.fst)
    (fun _ ↦ S.pairs) (fun _ ↦ restore_preserving S v)
  have rearrange := (MeasurePreserving.id S.root).prod (measurePreserving_prodAssoc (S.pairs.prod b) c d)
  have rot := (interchange S.root (S.pairs.prod b) (c.prod d)).comp rearrange
  exact ((MeasurePreserving.id (S.pairs.prod (rowLaw S i))).prod lift).comp
    ((Sources.exchange S.pairs b (rowLaw S i)).comp rot)

theorem split_preserving (v : Two.Consistent S K) (i : Slot q) :
    MeasurePreserving (splitAt K i) ((source S q).inputs (width i))
      ((draws S q).prod (freshLaw S i)) := by
  let l := (S.layer (i.val+1)).prod (S.layer 1)
  have layers := measurePreserving_piFinTwo (fun j ↦ S.layer (width i j))
  have changeSide : MeasurePreserving Prod.swap (S.root.prod (draws S q)) ((draws S q).prod S.root) :=
    Measure.measurePreserving_swap
  exact ((MeasurePreserving.id (draws S q)).prod (collect_preserving S v i)).comp
    ((measurePreserving_prodAssoc (draws S q) S.root l).comp (changeSide.prod layers))

end Proofs.BeeKEM.Security.Live.Repeated

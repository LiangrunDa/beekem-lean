module

public import Proofs.BeeKEM.Security.WideShuffle

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

abbrev Sample (P : Suite) (n m q h : Nat) :=
  Batch.Pool.Sample P (Side P n m q h) n h (count m q h)

abbrev Fresh (P : Suite) (m q h : Nat) :=
  ((Index m q h → Batch.Pair P) × (Fin h → Batch.Pair P)) × Row P m q h

def parts (K : Keys P) (x : Sample P n m q h) :
    (Side P n m q h × Bits n) × Fresh P m q h :=
  ((x.1.1.2, x.1.1.1.2), (fun j ↦ Repeated.restore K (x.2 j), fun l ↦ (x.1.2 l).1),
    x.1.1.1.1, fun l ↦ (x.1.2 l).2)

def take (inner : Bool) (x : Side P n m q h × Bits n) : Side P n m q h :=
  (x.1.1, if inner then x.2 else x.1.2)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

noncomputable abbrev samples (n m q h : Nat) : Measure (Sample P n m q h) :=
  Batch.Pool.samples (source S n m q h) n h (count m q h)

noncomputable def freshLaw (m q h : Nat) : Measure (Fresh P m q h) :=
  ((Measure.pi fun _ : Index m q h ↦ S.pairs).prod
    (Measure.pi fun _ : Fin h ↦ S.pairs)).prod (rowLaw S m q h)

instance (m q h : Nat) : IsProbabilityMeasure (freshLaw S m q h) :=
  by unfold freshLaw; infer_instance

theorem take_preserving (n m q h : Nat) (inner : Bool) :
    MeasurePreserving (take inner)
      ((sideLaw S n m q h).prod (uniform n)) (sideLaw S n m q h) := by
  cases inner
  · exact measurePreserving_fst
  · let a := (draws S m q h).prod (Position.block (uniform n) (q+1))
    have l : MeasurePreserving Prod.fst ((a.prod (uniform n)).prod (uniform n))
        (a.prod (uniform n)) := measurePreserving_fst
    exact l.comp (Sources.exchange a (uniform n) (uniform n))

variable {K : Keys P} [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem parts_preserving (v : Two.Consistent S K) (n m q h : Nat) :
    MeasurePreserving (parts K) (samples S n m q h)
      (((sideLaw S n m q h).prod (uniform n)).prod (freshLaw S m q h)) := by
  let t := Batch.Pool.extras (P := P) S.keys S.coins (count m q h)
  let a := Measure.pi fun _ : Fin h ↦ S.pairs
  let b := Measure.pi fun _ : Index m q h ↦ S.pairs
  have f := measurePreserving_arrowProdEquivProdArrow (Batch.Pair P)
    (Batch.Pool.Extra P (count m q h)) (Fin h) (fun _ ↦ S.pairs) (fun _ ↦ t)
  have g := measurePreserving_pi (fun _ : Index m q h ↦ S.pairs.map Prod.fst)
    (fun _ ↦ S.pairs) (fun _ ↦ Repeated.restore_preserving S v)
  let d := (S.root.prod (uniform n)).prod (sideLaw S n m q h)
  exact (shuffle S.root (uniform n) (sideLaw S n m q h) a (extrasLaw S m q h) b).comp
    (((MeasurePreserving.id d).prod f).prod g)

end Proofs.BeeKEM.Security.Live.Wide

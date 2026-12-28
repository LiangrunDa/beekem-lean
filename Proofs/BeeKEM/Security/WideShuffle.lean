module

public import Proofs.BeeKEM.Security.WideMerge
public import Proofs.BeeKEM.Security.RepeatedSplit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {A B C D E F : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace F]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    (e : Measure E) (f : Measure F)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] [SFinite e] [SFinite f]

theorem front :
    MeasurePreserving (fun x : (A × B) × C ↦ ((x.2, x.1.2), x.1.1))
      ((a.prod b).prod c) ((c.prod b).prod a) :=
  (Measure.measurePreserving_swap.prod (MeasurePreserving.id a)).comp
    ((Sources.exchange b a c).comp (Measure.measurePreserving_swap.prod (MeasurePreserving.id c)))

theorem pack :
    MeasurePreserving (fun x : ((A × D) × B × C) × E ↦
      (x.1.1.1, (x.2, x.1.2.1), x.1.1.2, x.1.2.2))
      (((a.prod d).prod (b.prod c)).prod e) (a.prod ((e.prod b).prod (d.prod c))) := by
  have shift : MeasurePreserving (fun x : (A × B) × E ↦ (x.1.1, x.2, x.1.2))
      ((a.prod b).prod e) (a.prod (e.prod b)) :=
    (measurePreserving_prodAssoc a e b).comp (Sources.exchange a b e)
  exact (measurePreserving_prodAssoc a (e.prod b) (d.prod c)).comp
    ((shift.prod (MeasurePreserving.id (d.prod c))).comp
      ((Sources.exchange (a.prod b) (d.prod c) e).comp
        ((Batch.Pool.regroup a d b c).prod (MeasurePreserving.id e))))

theorem shuffle :
    MeasurePreserving (fun x : (((A × B) × C) × D × E) × F ↦
      ((x.1.1.2, x.1.1.1.2), (x.2, x.1.2.1), x.1.1.1.1, x.1.2.2))
      ((((a.prod b).prod c).prod (d.prod e)).prod f)
      ((c.prod b).prod ((f.prod d).prod (a.prod e))) :=
  (pack (c.prod b) d e a f).comp
    (((front a b c).prod (MeasurePreserving.id (d.prod e))).prod (MeasurePreserving.id f))

theorem intoFirst :
    MeasurePreserving (fun x : ((A × B) × C) × D ↦ (((x.1.1.1, x.2), x.1.1.2), x.1.2))
      (((a.prod b).prod c).prod d) (((a.prod d).prod b).prod c) :=
  ((Sources.exchange a b d).prod (MeasurePreserving.id c)).comp
    (Sources.exchange (a.prod b) c d)

end Proofs.BeeKEM.Security.Live.Wide

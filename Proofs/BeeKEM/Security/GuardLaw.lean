module

public import Proofs.BeeKEM.Security.GuardDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated.Guard

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit) {i : Slot q} (u : Bool) (r : Earlier i)

theorem peer_preserving :
    MeasurePreserving (peer (P := P) r)
      ((bookLaw S q).prod (Measure.pi fun _ : Earlier i ↦ S.pairs)) (bookLaw S q) := by
  have take := measurePreserving_eval (fun _ : Earlier i ↦ S.pairs) r
  exact ((FiniteRefresh.preserving (fun _ : Entry q ↦ S.pairs) (early i r)).prod
    (MeasurePreserving.id (rowsLaw S q))).comp
    ((Sources.exchange (tableLaw S q) (rowsLaw S q) S.pairs).comp
      ((MeasurePreserving.id (bookLaw S q)).prod take))

theorem renew_preserving :
    MeasurePreserving (renew u r) ((draws S q).prod (freshLaw S i)) (draws S q) := by
  have reg := Batch.Pool.regroup (bookLaw S q) (bookLaw S q) (S.pairs.prod (rowLaw S i))
    (Measure.pi fun _ : Earlier i ↦ S.pairs)
  exact (swap_preserving S u q).comp (((self_preserving S i).prod (peer_preserving S r)).comp
    (reg.comp ((swap_preserving S u q).prod (MeasurePreserving.id (freshLaw S i)))))

variable [Countable P.PK] [Countable P.SK]
    [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.Coins]

theorem world_preserving {K : Keys P} (v : Two.Consistent S K) :
    MeasurePreserving (world K u r) ((source S q).inputs (width i)) (draws S q) := by
  have h := (renew_preserving S u r).comp (split_preserving S v i)
  refine h.congr (measurable_of_countable _) ?_
  exact ((side_preserving S i).quasiMeasurePreserving.ae (valid S q v)).mono
    fun x hx ↦ world_eq u r x hx

end Proofs.BeeKEM.Security.Live.Repeated.Guard

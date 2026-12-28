module

public import Proofs.BeeKEM.Security.SelectMask

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (M : Mask m q)

def refresh (i : Slot q) (s : Draw P m q h × Fresh P m q h) : Draw P m q h :=
  (assign M i (s.1.1, s.2.1), Function.update s.1.2 i s.2.2)

def world (K : Keys P) (i : Slot q) (x : Sample P n m q h) : Draw P m q h :=
  refresh M i (x.1.1.2.1.1, (parts K x).2)

def scene (K : Keys P) (i : Slot q) (x : Sample P n m q h) : Side P n m q h :=
  ((world M K i x, x.1.1.2.1.2), x.1.1.2.2)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

theorem refresh_preserving (h : Nat) (i : Slot q) :
    MeasurePreserving (refresh M i) ((draws S m q h).prod (freshLaw S m q h)) (draws S m q h) := by
  let d := (Measure.pi fun _ : Index m q h ↦ S.pairs).prod (Measure.pi fun _ : Fin h ↦ S.pairs)
  exact ((assign_preserving M h i S.pairs).prod
    (FiniteRefresh.preserving (fun _ : Slot q ↦ rowLaw S m q h) i)).comp
    (Batch.Pool.regroup (namesLaw S m q h) (rowsLaw S m q h) d (rowLaw S m q h))

variable {K : Keys P} [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem scene_preserving (v : Two.Consistent S K) (n h : Nat) (i : Slot q) :
    MeasurePreserving (scene M K i) (samples S n m q h) (sideLaw S n m q h) := by
  let t := Position.block (uniform n) (q+1)
  have rearrange := intoFirst (draws S m q h) t (uniform n) (freshLaw S m q h)
  have side := (take_preserving S n m q h false).prod (MeasurePreserving.id (freshLaw S m q h))
  exact (((refresh_preserving M S h i).prod (MeasurePreserving.id t)).prod
    (MeasurePreserving.id (uniform n))).comp (rearrange.comp (side.comp (parts_preserving S v n m q h)))

end Proofs.BeeKEM.Security.Live.Wide.Select

module

public import Proofs.BeeKEM.Security.WideSplit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

def refresh (i : Slot q) (s : Draw P m q h × Fresh P m q h) : Draw P m q h :=
  (merge i (s.1.1, s.2.1), Function.update s.1.2 i s.2.2)

def world (K : Keys P) (i : Slot q) (x : Sample P n m q h) : Draw P m q h :=
  refresh i (x.1.1.2.1.1, (parts K x).2)

def scene (K : Keys P) (i : Slot q) (inner : Bool) (x : Sample P n m q h) : Side P n m q h :=
  ((world K i x, x.1.1.2.1.2), if inner then x.1.1.1.2 else x.1.1.2.2)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

theorem refresh_preserving (m h : Nat) (i : Slot q) :
    MeasurePreserving (refresh i) ((draws S m q h).prod (freshLaw S m q h)) (draws S m q h) := by
  let d := (Measure.pi fun _ : Index m q h ↦ S.pairs).prod (Measure.pi fun _ : Fin h ↦ S.pairs)
  exact ((merge_preserving m h i S.pairs).prod
    (FiniteRefresh.preserving (fun _ : Slot q ↦ rowLaw S m q h) i)).comp
    (Batch.Pool.regroup (namesLaw S m q h) (rowsLaw S m q h) d (rowLaw S m q h))

variable {K : Keys P} [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem scene_preserving (v : Two.Consistent S K) (n m h : Nat) (i : Slot q) (inner : Bool) :
    MeasurePreserving (scene K i inner) (samples S n m q h) (sideLaw S n m q h) := by
  let t := Position.block (uniform n) (q+1)
  have rearrange := intoFirst (draws S m q h) t (uniform n) (freshLaw S m q h)
  have side := (take_preserving S n m q h inner).prod (MeasurePreserving.id (freshLaw S m q h))
  exact (((refresh_preserving S m h i).prod (MeasurePreserving.id t)).prod
    (MeasurePreserving.id (uniform n))).comp (rearrange.comp (side.comp (parts_preserving S v n m q h)))

theorem world_valid (v : Two.Consistent S K) (n m h : Nat) (i : Slot q) :
    ∀ᵐ x ∂samples S n m q h, Valid K (world K i x) := by
  let t := Position.block (uniform n) (q+1)
  have l : MeasurePreserving Prod.fst (sideLaw S n m q h) ((draws S m q h).prod t) :=
    measurePreserving_fst
  have a : MeasurePreserving Prod.fst ((draws S m q h).prod t) (draws S m q h) :=
    measurePreserving_fst
  exact (a.comp (l.comp (scene_preserving S v n m h i false))).quasiMeasurePreserving.ae
    (valid S m q h v)

end Proofs.BeeKEM.Security.Live.Wide

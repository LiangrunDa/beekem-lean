module

public import Proofs.BeeKEM.Security.VarySample
public import Proofs.BeeKEM.Security.Raw
public import Proofs.BeeKEM.Security.RawIdentity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

abbrev Grid (n q h : Nat) := Slot q → Fin h → Bits n
abbrev Reserve (P : Suite) (n m q h : Nat) := Side P n m q h × Grid n q h
abbrev Trial (P : Suite) (n m q h : Nat) :=
  Raw.Sample P (Reserve P n m q h) n h (count m q h)

def strip (w : Trial P n m q h) : Sample P n m q h :=
  (((w.1.1.1.1, w.1.1.1.2.1), w.1.1.2), w.1.2)

def refreshAt (K : Keys P) (i : Slot q) (w : Trial P n m q h) : Reserve P n m q h :=
  (scene K i false (strip w), Function.update w.1.1.1.2.2 i w.2)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

noncomputable abbrev grid (n q h : Nat) : Measure (Grid n q h) :=
  Measure.pi fun _ : Slot q ↦ Measure.pi fun _ : Fin h ↦ uniform n

noncomputable abbrev reserve (S : Sources P Unit) (n m q h : Nat) :
    Measure (Reserve P n m q h) :=
  (sideLaw S n m q h).prod (grid n q h)

noncomputable def supply (S : Sources P Unit) (n m q h : Nat) : Sources P (Reserve P n m q h) where
  root := S.root
  side := reserve S n m q h
  pairs := S.pairs
  keys := S.keys
  coins := S.coins
  root_prob := inferInstance
  side_prob := inferInstance
  pairs_prob := inferInstance
  keys_prob := inferInstance
  coins_prob := inferInstance

variable (S : Sources P Unit)

theorem peel (n m q h : Nat) :
    MeasurePreserving (fun w : Trial P n m q h ↦ ((strip w, w.1.1.1.2.2), w.2))
      (Raw.samples (supply S n m q h) n h (count m q h))
      (((samples S n m q h).prod (grid n q h)).prod (Measure.pi fun _ : Fin h ↦ uniform n)) := by
  let r := source S n m q h
  exact (Varying.pull (S.root.prod (uniform n)) (sideLaw S n m q h) (grid n q h)
    (Measure.pi fun _ : Fin h ↦ Batch.Pool.localLaw r (count m q h))
    (Batch.Pool.pool r (count m q h))).prod (MeasurePreserving.id _)

variable {K : Keys P} [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem refresh_preserving (v : Two.Consistent S K) (n m h : Nat) (i : Slot q) :
    MeasurePreserving (refreshAt K i) (Raw.samples (supply S n m q h) n h (count m q h))
      (reserve S n m q h) := by
  have change := FiniteRefresh.refresh_preserving
    (fun _ : Slot q ↦ Measure.pi fun _ : Fin h ↦ uniform n) (samples S n m q h) i
  exact ((scene_preserving S v n m h i false).prod (MeasurePreserving.id (grid n q h))).comp
    (change.comp (peel S n m q h))

end Proofs.BeeKEM.Security.Live.Wide.Plain

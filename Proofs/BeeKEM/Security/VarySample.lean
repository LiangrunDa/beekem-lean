module

public import Proofs.BeeKEM.Security.VaryPacket
public import Proofs.BeeKEM.Security.Flex

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Varying

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

abbrev Grid (P : Suite) (q h : Nat) := Slot q → Fin h → P.DK
abbrev Reserve (P : Suite) (n m q h : Nat) := Side P n m q h × Grid P q h
abbrev Trial (P : Suite) (n m q h : Nat) :=
  Flex.Sample P (Reserve P n m q h) n h (count m q h)

def strip (w : Trial P n m q h) : Sample P n m q h :=
  (((w.1.1.1.1, w.1.1.1.2.1), w.1.1.2), w.1.2)

def refreshAt (K : Keys P) (i : Slot q) (w : Trial P n m q h) : Reserve P n m q h :=
  (scene K i false (strip w), Function.update w.1.1.1.2.2 i w.2)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

noncomputable abbrev grid (S : Sources P Unit) (q h : Nat) : Measure (Grid P q h) :=
  Measure.pi fun _ : Slot q ↦ Measure.pi fun _ : Fin h ↦ S.keys

noncomputable abbrev reserve (S : Sources P Unit) (n m q h : Nat) :
    Measure (Reserve P n m q h) :=
  (sideLaw S n m q h).prod (grid S q h)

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

theorem pull {A B C D E : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] [MeasurableSpace E] (a : Measure A) (b : Measure B) (c : Measure C)
    (d : Measure D) (e : Measure E)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] [SFinite e] :
    MeasurePreserving (fun x : ((A × B × C) × D) × E ↦
      ((((x.1.1.1, x.1.1.2.1), x.1.2), x.2), x.1.1.2.2))
      (((a.prod (b.prod c)).prod d).prod e) ((((a.prod b).prod d).prod e).prod c) := by
  have split := (measurePreserving_prodAssoc a b c).symm _
  exact (Sources.exchange ((a.prod b).prod d) c e).comp
    (((Sources.exchange (a.prod b) c d).comp
      (split.prod (MeasurePreserving.id d))).prod (MeasurePreserving.id e))

variable (S : Sources P Unit)

theorem peel (n m q h : Nat) :
    MeasurePreserving (fun w : Trial P n m q h ↦ ((strip w, w.1.1.1.2.2), w.2))
      (Flex.samples (supply S n m q h) n h (count m q h))
      (((samples S n m q h).prod (grid S q h)).prod (Measure.pi fun _ : Fin h ↦ S.keys)) := by
  let r := source S n m q h
  exact (pull (S.root.prod (uniform n)) (sideLaw S n m q h) (grid S q h)
    (Measure.pi fun _ : Fin h ↦ Batch.Pool.localLaw r (count m q h))
    (Batch.Pool.pool r (count m q h))).prod (MeasurePreserving.id _)

variable {K : Keys P} [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem refresh_preserving (v : Two.Consistent S K) (n m h : Nat) (i : Slot q) :
    MeasurePreserving (refreshAt K i) (Flex.samples (supply S n m q h) n h (count m q h))
      (reserve S n m q h) := by
  have change := FiniteRefresh.refresh_preserving
    (fun _ : Slot q ↦ Measure.pi fun _ : Fin h ↦ S.keys) (samples S n m q h) i
  exact ((scene_preserving S v n m h i false).prod (MeasurePreserving.id (grid S q h))).comp
    (change.comp (peel S n m q h))

end Proofs.BeeKEM.Security.Live.Wide.Varying

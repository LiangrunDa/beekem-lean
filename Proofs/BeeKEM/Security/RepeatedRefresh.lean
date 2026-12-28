module

public import Proofs.BeeKEM.Security.RepeatedSplit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

def swapIf (u : Bool) (x : Draw P q) : Draw P q := (book x u, book x (!u))

def refreshSelf (i : Slot q) (z : Book P q × Batch.Pair P × Row P i) : Book P q :=
  (Function.update z.1.1 i.succ z.2.1, Function.update z.1.2 i z.2.2)

def refreshPeer (i : Slot q) (z : Book P q × (Earlier i → Batch.Pair P)) : Book P q :=
  (Batch.Pool.replaceHead (show i.val + 1 ≤ q + 2 by omega) (z.1.1, z.2), z.1.2)

def refresh (u : Bool) (i : Slot q) (z : Draw P q × Fresh P i) : Draw P q :=
  swapIf u (refreshSelf i (book z.1 u, z.2.1), refreshPeer i (book z.1 (!u), z.2.2))

def overlay (K : Keys P) (u : Bool) (i : Slot q) (x : Sample P i) : Draw P q :=
  refresh u i (splitAt K i x)

theorem self_book (K : Keys P) (u : Bool) (i : Slot q) (x : Sample P i) :
    book (overlay K u i x) u =
      refreshSelf i (book x.1.2 u, (x.2 0).1.1, x.1.1, (x.2 0).2, x.2 1) := by
  cases u <;> rfl

theorem peer_book (K : Keys P) (u : Bool) (i : Slot q) (x : Sample P i) :
    book (overlay K u i x) (!u) =
      refreshPeer i (book x.1.2 (!u), fun j ↦ restore K ((x.2 0).1.2 j)) := by
  cases u <;> rfl

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

theorem swap_preserving (u : Bool) (q : Nat) :
    MeasurePreserving (swapIf u) (draws S q) (draws S q) := by
  cases u
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_swap

theorem self_preserving (i : Slot q) :
    MeasurePreserving (refreshSelf i) ((bookLaw S q).prod (S.pairs.prod (rowLaw S i))) (bookLaw S q) :=
  ((FiniteRefresh.preserving (fun _ : Entry q ↦ S.pairs) i.succ).prod
    (FiniteRefresh.preserving (rowLaw S) i)).comp
    (Batch.Pool.regroup (tableLaw S q) (rowsLaw S q) S.pairs (rowLaw S i))

theorem peer_preserving (i : Slot q) :
    MeasurePreserving (refreshPeer i)
      ((bookLaw S q).prod (Measure.pi fun _ : Earlier i ↦ S.pairs)) (bookLaw S q) :=
  ((Batch.Pool.replaceHead_preserving (show i.val + 1 ≤ q + 2 by omega) S.pairs).prod
    (MeasurePreserving.id (rowsLaw S q))).comp
    (Sources.exchange (tableLaw S q) (rowsLaw S q) (Measure.pi fun _ : Earlier i ↦ S.pairs))

theorem refresh_preserving (u : Bool) (i : Slot q) :
    MeasurePreserving (refresh u i) ((draws S q).prod (freshLaw S i)) (draws S q) := by
  have r := Batch.Pool.regroup (bookLaw S q) (bookLaw S q) (S.pairs.prod (rowLaw S i))
    (Measure.pi fun _ : Earlier i ↦ S.pairs)
  exact (swap_preserving S u q).comp (((self_preserving S i).prod (peer_preserving S i)).comp
    (r.comp ((swap_preserving S u q).prod (MeasurePreserving.id (freshLaw S i)))))

variable {K : Keys P} [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem overlay_preserving (u : Bool) (i : Slot q) (v : Two.Consistent S K) :
    MeasurePreserving (overlay K u i) ((source S q).inputs (width i)) (draws S q) :=
  (refresh_preserving S u i).comp (split_preserving S v i)

end Proofs.BeeKEM.Security.Live.Repeated

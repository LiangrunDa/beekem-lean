module

public import Proofs.BeeKEM.Security.PhaseTrafficScanFilteredDelivery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Online Serial throughRow)
open Pack.Labeling (Site Limits Palette permitted_initial permitted_row)
open Learning.BatchFit.Prune
open Learning.Joint.Meter.Color (Lookup Program)
open Pack.Meter (Routine)
open Cost (Tick ViewBound)

namespace Intervals
open Timing
open Frontier (users)
open Bands.Mirror (minimum)
open Oracle.RandomBits (SameTraining)
open Learning.Joint (outputs)
open Phase.Auto (Cuts)

namespace Breaks
open Presence

section One
variable {m q k r : Nat} {t : Transcript (User m)}

def Ordered (q k r : Nat) (t : Transcript (User m)) : Prop :=
  ∀ i : Wide.Slot q, Common.Targets (Common.all m) t.log i →
    ∃ E : Finset (User m × Wide.Slot q), (users t.log).card + E.card ≤ r ∧
      ∀ x u j, Adjacent t.log x u j → EarlierLeak t.log k x u j →
        j.val+1 ∈ t.dag.atEvent (i.val+1) →
        (x,j) ∈ E ∨ RoundTrip t x u j

theorem Delivered.ordered (ok : Delivered q k r t) : Ordered q k r t := by
  obtain ⟨E,small,route⟩ := ok
  exact fun _ _ ↦ ⟨E,small,fun x u j adj leak _ ↦ route x u j adj leak⟩

theorem Ordered.routed (log : Recorded t) (ok : Ordered q k r t) : Routed q k r t := by
  intro i target
  obtain ⟨E,small,route⟩ := ok i target
  exact ⟨E,small,fun x u j adj leak dep ↦
    (route x u j adj leak dep.in_view).imp_right fun trip ↦ .inr (.inr (trip.receipt log adj))⟩

theorem Ordered.sides (small : (users t.log).card ≤ r) (log : Actual t.dag t.log)
    (sides : ∀ i : Wide.Slot q, Common.Targets (Common.all m) t.log i →
      ∀ x s, Query.compromise x s ∈ t.log →
      (∀ j : Wide.Slot q, Query.update x (j.val+1) ∈ t.log → j.val+1 ∉ s) ∨
        i.val+1 ∈ s ∨
        (∀ j : Wide.Slot q, Query.update x (j.val+1) ∈ t.log →
          j.val+1 ∈ t.dag.atEvent (i.val+1) → j.val+1 ∈ s)) :
    Ordered q k r t := by
  refine fun i target ↦ ⟨∅,by simpa using small,?_⟩
  rintro x u j adj ⟨w,_,up,s,c,seen,_,absent⟩ prev
  apply False.elim
  rcases sides i target x s c with early | found | other
  · exact early _ up seen
  · exact absent (t.dag.event_subset (log.closed x s c) found prev)
  exact absent (other _ adj.2.1 prev)

end One

variable {P : Nat → Suite} {bits m q N h : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

open Filtered.Selective (Tiny)
open MeasureTheory
variable {r : Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

def Schedules (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (r : Nat) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := Public.visible ((D.derived (f z)).game.run
      (A z (Derived.tags x)) k (fun _ ↦ false) (x,y))
    Game.Accept k true t →
      r < (users t.log).card + (Count.issues t.log).card / (k+1) → Ordered (q z) k r t

theorem Schedules.almost (ok : Schedules hh K e S f A r) : Almost hh K e S f A r := by
  intro z k hk upper
  refine (ok z k hk upper).mono ?_
  intro x valid y D win i target wallet large
  have actual := recorded D (f z) (A z (Derived.tags x)) k (fun _ ↦ false) (x,y)
  exact Routed.focused actual.toTruth
    (fun accepted ↦ (valid y accepted large).routed actual) win i target wallet large

theorem Schedules.adequate (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (tiny : ∀ z, Tiny (J z)) (ok : Schedules hh K e S f A r) :
    Filtered.Adequate (base bits N pm pq r) J hh K e S f A :=
  single_adequate pm pq r lim tiny ok.almost

end Breaks

end Intervals

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows

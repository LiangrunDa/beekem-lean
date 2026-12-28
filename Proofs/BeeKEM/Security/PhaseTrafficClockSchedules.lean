module

public import Proofs.BeeKEM.Security.PhaseTrafficClockDelivery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

open Learning.Joint (outputs)
open Filtered.Selective (Tiny)
open Phase.Auto (Cuts)
open Oracle.RandomBits (SameTraining)

variable {P : Nat → Suite} {bits m q N h : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

open MeasureTheory
open Lottery.Retry (mean_const)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

variable {r : Nat}

def Calendars (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (r : Nat) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ C : Fin (r+2) → Schedule (m z),
    ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
      let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
      let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k
        (fun _ ↦ false) (x,y))
      Game.Accept k true t → ∃ a, Scheduled (C a) (q z) t

theorem Calendars.almost (ok : Calendars hh K e S f A r) :
    Almost hh K e S f A r := by
  intro z k lo hi
  obtain ⟨C,valid⟩ := ok z k lo hi
  refine ⟨fun a ↦ diagram (C a),valid.mono ?_⟩
  intro x good y D win i active _
  obtain ⟨a,h⟩ := good y win
  exact ⟨a,(h.fits (Truth.derived D (f z) (A z (Derived.tags x)) k (fun _ ↦ false) (x,y))) i active⟩

def Session (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (test : ∀ z, Nat → Trace (m z) → Prop) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k
      (fun _ ↦ false) (x,y))
    Game.Accept k true t → test z k t

theorem calendars_of_batches (rates : ∀ z, Nat → Fin (r+2) → User (m z) → Nat)
    (ok : Session hh K e S f A (fun z k t ↦ ∃ i, Batches (rates z k i) (q z) t)) :
    Calendars hh K e S f A r := by
  intro z k lo hi
  refine ⟨fun i ↦ batches (rates z k i),(ok z k lo hi).mono ?_⟩
  intro x good y D t win
  obtain ⟨a,h⟩ := good y win
  exact ⟨a,h.scheduled (Truth.derived D (f z) (A z (Derived.tags x)) k (fun _ ↦ false) (x,y))⟩

theorem calendars_of_barrier
    (ok : Session hh K e S f A (fun z _ t ↦ Barrier (q z) t)) : Calendars hh K e S f A 0 := by
  apply calendars_of_batches (fun _ _ _ _ ↦ 1)
  intro z k lo hi
  exact (ok z k lo hi).mono fun _ good y win ↦ ⟨0,(good y win).batches⟩

theorem Calendars.adequate (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (tiny : ∀ z, Tiny (J z)) (ok : Calendars hh K e S f A r) :
    Filtered.Adequate (base bits N pm pq) J hh K e S f A :=
  ClockRows.adequate pm pq lim tiny ok.almost

theorem batches_adequate (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1)) (tiny : ∀ z, Tiny (J z))
    (rates : ∀ z, Nat → Fin (r+2) → User (m z) → Nat)
    (ok : Session hh K e S f A (fun z k t ↦ ∃ i, Batches (rates z k i) (q z) t)) :
    Filtered.Adequate (base bits N pm pq) J hh K e S f A :=
  (calendars_of_batches rates ok).adequate pm pq lim tiny

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows

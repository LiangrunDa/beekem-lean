module

public import Proofs.BeeKEM.Security.PhaseTrafficScanRisk
public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorSchedule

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
open Bands
open Timing
open Frontier (users)

variable {m q k r : Nat} {t : Transcript (User m)}

theorem test_iff (log : EntryLog t.dag t.log) (seq : Serial 1 t.log)
    (large : LongWindow.Keeps k t.log) (small : (users t.log).card ≤ r) :
    Mirror.Test r q k t ↔ Common.clear q (Common.all m) k t = true :=
  ⟨fun ok ↦ ok.1,long log seq large small⟩

theorem budget_iff (log : EntryLog t.dag t.log) (seq : Serial 1 t.log)
    (bound : t.log.length ≤ q+1) (large : q+2 ≤ k) (room : m+1 ≤ r) :
    Mirror.Test r q k t ↔ Common.clear q (Common.all m) k t = true :=
  test_iff log seq (LongWindow.by_budget bound large)
    ((Finset.card_le_univ (users t.log)).trans (by simpa [Wide.User] using room))

theorem natural (log : RealLog t.dag t.log) (seq : Serial 1 t.log)
    (large : LongWindow.Keeps k t.log) (small : (users t.log).card ≤ r)
    (safe : BeePred t.dag k t.log) (locality : LongWindow.Local t.dag t.log) :
    Mirror.Test r q k t :=
  (test_iff log.toEntryLog seq large small).mpr
    ((locality.clear log.toEntryLog safe (.inr (.inl (large.few log.toActual)))).all log.time seq k)

theorem local_or_few (log : RealLog t.dag t.log) (seq : Serial 1 t.log)
    (small : (users t.log).card ≤ r) (safe : BeePred t.dag k t.log)
    (policy : (LongWindow.Keeps k t.log ∧ LongWindow.Local t.dag t.log) ∨
      (¬LongWindow.Keeps k t.log ∧ Common.clear q (Common.all m) k t = true ∧
        Mirror.minimum q k (Common.all m) t ≤ r)) :
    Mirror.Test r q k t := by
  rcases policy with ⟨large,c⟩ | ⟨_,ok⟩
  · exact natural log seq large small safe c
  exact ok

variable {m q : Nat → Nat}

def tables (m q : Nat → Nat) (r : Nat) :
    Family m q (Mirror.sizes m q r) (fun z ↦ m z+2) where
  positive _ := Mirror.positive ..
  rows z _ := Mirror.basis (m z) (q z) r
  field z _ := Bands.feature (m z) (q z)
  routine z _ := ⟨Mirror.search (m z) (q z) r,3⟩
  read z _ := ⟨Bands.Work.observe (m z) (q z),2⟩
  stable _ _ := sender_preserves _ _

theorem fast (r : Nat) (pq : PolyBound q) : (tables m q r).Fast := by
  have fare := Bands.Work.price_poly pq (PolyBound.const r)
  refine ⟨_,_,fare.add (PolyBound.const 2),fare.add (PolyBound.const 8),?_⟩
  intro z k _
  exact ⟨(by change 3 ≤ Bands.Work.price _ _ + 8; omega),Nat.le_add_left _ _,
    Mirror.search_fast ..,fun j xs len views ↦
      (Bands.Work.observe_steps _ _ r j xs len views).trans (Nat.le_add_right _ 2)⟩

open Phase.Auto (Cuts)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (originals DerivedCode)

variable {P : Nat → Suite} {σ : Nat → Type} {bits h N : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {B : Derived.Actors P bits m q}

open MeasureTheory
open Lottery.Retry (mean_const)
open Residual (Amount magnitude)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {S : ∀ z, Sources (P z) Unit}

theorem scope (ok : Mirror.Scope hh K e S f B r) :
    Shard.Unary.Covered J hh K e S f B ((tables m q r).rules bits N) := by
  apply Family.ideal
  intro z k pos
  refine (ok z k pos).mono fun x good y win ↦ ?_
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  exact tested (good y win) (Pack.serial_derived D (f z) _ k (fun _ ↦ false) (x,y))

theorem divide (bound : ∀ z tags, Game.QueryBound (B z tags) (q z+1))
    (policy : ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
      let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
      let t := Public.visible ((D.derived (f z)).game.run (B z (Derived.tags x)) k
        (fun _ ↦ false) (x,y))
      Game.Accept k true t →
        if q z + 2 ≤ k then (users t.log).card ≤ r ∧ LongWindow.Local t.dag t.log
        else Mirror.Test r (q z) k t) :
    Mirror.Scope hh K e S f B r := by
  intro z k hk
  refine (policy z k hk).mono fun x good y win ↦ ?_
  have ok := good y win
  split at ok
  · rename_i large
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let A := B z (Derived.tags x)
    let w := fun _ : Nat ↦ false
    have len := (bound z (Derived.tags x)).length (D.derived (f z)).game k w (x,y)
    exact natural (real_log_derived D k (x,y) w A (f z)) (Pack.serial_derived D (f z) A k w (x,y))
      (LongWindow.by_budget len large) ok.1 win.1 ok.2
  exact ok

end Intervals

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows

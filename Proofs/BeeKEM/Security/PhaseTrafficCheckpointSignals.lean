module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointAudit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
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

variable {P : Nat → Suite} {bits m q N h W : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

variable {r z k : Nat} {F : Names.Batch.Flags m q}

def plain (m q : Nat → Nat) : Names.Batch.Flags m q := fun z _ ↦ every (m z) (q z)

def plainCode (m q : Nat → Nat) : Codes (plain m q) :=
  fun _ _ ↦ ⟨⟨fun _ _ ↦ ⟨1,1⟩,fun _ _ ↦ rfl⟩,1⟩

theorem plain_fast : Fast (plainCode m q) :=
  ⟨PolyBound.const 2,fun _ ↦ 1,PolyBound.const 1,fun _ _ _ ↦
    ⟨le_rfl,fun _ _ _ _ ↦ le_rfl⟩⟩

theorem plain_steady : Steady (plain m q) :=
  fun _ _ _ _ _ _ _ ↦ rfl

abbrev Starts (m : Nat → Nat) := ∀ z, Nat → User (m z) → Prop

open MeasureTheory
open Lottery.Retry (mean_const)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

variable {keep early : Starts m}

theorem Sessions.of_test
    {templates : ∀ z, Nat → Fin (r+2) → Template (m z) (q z) (W z)}
    {D : Names.Fields m q W}
    {property : ∀ z, Nat → Trace (m z) → Prop}
    (played : Session hh K e S f A property)
    (sufficient : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, Truth t →
      Game.Accept k true t → property z k t → Checked (D z k) (templates z k) t) :
    Sessions D hh K e S f A r := by
  intro z k lo hi
  refine ⟨templates z k,(played z k lo hi).mono ?_⟩
  intro x valid y D t win
  exact sufficient z k lo hi t
    (Truth.derived D (f z) (A z (Derived.tags x)) k (fun _ ↦ false) (x,y)) win (valid y win)

theorem Sessions.of_reports
    (ok : Session hh K e S f A (fun z k t ↦
      Direct (F z k) (keep z k) t ∧ Reports (F z k) (keep z k) t)) :
    Sessions F hh K e S f A 0 :=
  .of_test (templates := fun z k _ ↦ flag (q z) (keep z k))
    ok (fun _ _ _ _ _ good _ ready ↦ certified ready.1 ready.2 good.log.toActual)

theorem Sessions.of_verified
    (ok : Session hh K e S f A (fun z k t ↦
      Direct (F z k) (keep z k) t ∧ Verified (F z k) (keep z k) t)) :
    Sessions F hh K e S f A 0 :=
  .of_test (templates := fun z k _ ↦ flag (q z) (keep z k))
    ok (fun _ _ _ _ _ _ _ ready ↦ ready.2.checked ready.1)

theorem Sessions.of_sends
    (ok : Session hh K e S f A (fun z k t ↦
      Sent (F z k) (keep z k) t ∧
        (Reports (F z k) (keep z k) t ∨ Verified (F z k) (keep z k) t))) :
    Sessions F hh K e S f A 0 :=
  .of_test (templates := fun z k _ ↦ flag (q z) (keep z k))
    ok (fun _ _ _ _ _ good _ ready ↦ ready.2.elim
      (fun seen ↦ certified ready.1.direct seen good.log.toActual)
      (fun verified ↦ verified.checked ready.1.direct))

theorem Sessions.of_batches
    (ok : Session hh K e S f A (fun z k t ↦
      Names.Batch.Delivered (F z k) t ∧
        (Reports (F z k) (fun _ ↦ True) t ∨ Verified (F z k) (fun _ ↦ True) t))) :
    Sessions F hh K e S f A 0 := by
  apply Sessions.of_test (templates := fun z _ _ ↦ flag (q z) (fun _ ↦ True)) ok
  intro z k _ _ t good _ ready
  have direct := Checkpoints.of_batches (ready.1.aligned good)
  exact ready.2.elim (fun seen ↦ certified direct seen good.log.toActual)
    (fun verified ↦ verified.checked direct)

theorem Sessions.of_open
    (ok : Session hh K e S f A (fun z k ↦ Open (q z) (early z k))) :
    Sessions (plain m q) hh K e S f A 0 :=
  .of_test (templates := fun z k _ ↦ setup (q z) (early z k)) ok
    (fun _ _ _ _ _ good _ order ↦ order.checked good.log.toActual)

theorem Sessions.of_choices
    {possible : ∀ z, Nat → Fin (r+2) → User (m z) → Prop}
    (ok : Session hh K e S f A (fun z k t ↦ ∃ a, Open (q z) (possible z k a) t)) :
    Sessions (plain m q) hh K e S f A r := by
  apply Sessions.of_test (templates := fun z k a ↦ setup (q z) (possible z k a)) ok
  intro z k _ _ t good _ valid i hit
  obtain ⟨a,order⟩ := valid
  obtain ⟨_,fit⟩ := order.checked good.log.toActual i hit
  exact ⟨a,fit⟩

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

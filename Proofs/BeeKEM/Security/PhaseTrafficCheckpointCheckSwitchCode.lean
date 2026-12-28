module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckSwitchActor
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCode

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

namespace Check

namespace Switch

open Live.Wave
open Paths (Path verifyList)

open Growing.RepeatedRecovery.Broadcast.CommonRound
open Wide.Select.Meter (Actor)
open Private (Original Tagged rawPlayer flexPlayer RawFast FlexFast)
open Private.Window (Book)

abbrev users (_ : Nat) := 2
abbrev queries (_ : Nat) := 30
abbrev tosses (_ : Nat) := 1
abbrev widths (n : Nat → Nat) := fun z ↦ n z+1
abbrev states (P : Nat → Suite) (n : Nat → Nat) := fun z ↦ State (P z) (n z+1)

variable (P : Nat → Suite) (n : Nat → Nat)

abbrev Ballot := Bool → Bool → Bool

def coin (j : Nat) : Bool := decide (j % 2 = 1)

def entries : Rows.Seeds users :=
  fun j _ _ ↦ ⟨Vector.ofFn (early (coin j)),9⟩

theorem entry (j z k : Nat) : Rows.marks entries j z k = early (coin j) := by
  funext x
  change (Vector.ofFn (early (coin j)))[x.val] = early (coin j) x
  rw [Vector.getElem_ofFn]

theorem small : Rows.Budget entries :=
  ⟨_,PolyBound.const 9,fun _ _ _ _ ↦ le_rfl⟩

def ledger : Book users queries (fun _ ↦ 32) (fun _ ↦ 2) := Rows.book queries entries

theorem fast : ledger.Fast := Rows.book_fast queries (PolyBound.const 2) small

variable (vote : Bool → Ballot)

def plain : Original P (widths n) users (states P n) tosses :=
  fun z b ↦
    let spill := coin b.val
    ⟨actor spill (bits _ (n z) true (vote spill)),12⟩

def derived : Tagged P (widths n) users queries (states P n) tosses :=
  fun z b ↦
    let spill := coin b.val
    ⟨fun tags ↦ ⟨actor spill (bits _ (n z) (decide (tags 0 = tags 1)) (vote spill)),6⟩,12⟩

theorem plain_fast : RawFast queries (plain P n vote) := by
  refine ⟨⟨_,PolyBound.const 12,fun _ _ ↦ le_rfl⟩,_,PolyBound.const (Machine.price 31 (101+22)),?_⟩
  intro z i
  exact bound _ _ (bits_steps _ _ _ _)

theorem derived_fast : FlexFast (derived P n vote) := by
  refine ⟨⟨_,PolyBound.const 12,fun _ _ ↦ le_rfl⟩,_,PolyBound.const (Machine.price 31 (101+22)),?_⟩
  intro z i tags
  exact ⟨Nat.le_of_ble_eq_true rfl,bound _ _ (bits_steps _ _ _ _)⟩

theorem plain_select (z : Nat) (i : Fin (Private.count tosses z)) :
    Chooses (coin i.val) (rawPlayer queries (plain P n vote) i.val z) := by
  change Chooses _ ((Private.fix (plain P n vote) i.val z).player 31)
  rw [Private.fix_eq]
  exact permitted _ _

theorem derived_select (z : Nat) (i : Fin (Private.count tosses z))
    (tags : Wide.Slot 30 → (P z).PK) :
    Chooses (coin i.val) (flexPlayer (derived P n vote) i.val z tags) := by
  change Chooses _ (((Private.fix (derived P n vote) i.val z) tags).value.player 31)
  rw [Private.fix_eq]
  exact permitted _ _

theorem raw : Rows.Raw queries entries (plain P n vote) := by
  intro z k _ _ j _
  rw [entry]
  exact (plain_select P n vote z j).allowed

theorem flex : Rows.Flex entries (derived P n vote) := by
  intro z k _ _ j tags
  rw [entry]
  exact (derived_select P n vote z j tags).allowed

end Switch

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

module

public import Proofs.BeeKEM.Security.SelectLevelsClockMarkCode

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Scan (later lastAdd issuedAfter)

variable {i j : Slot q} {hh : 0 < h} {k c r d : Nat} {t : Transcript (User m)}
    {x : User m} {s : View} {qs : List (Query (User m))}

open Timing (counter EntryLog)
open Turns (visible atSlot)
open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter (first first_steps first_value)
open Wide.Select.Meter.Log (Tables records Fits extract extract_value extract_steps extractBound
  extract_poly fits later_steps lastAdd_steps laterBound addBound later_poly)

variable {N : Nat} {R : Tables m}

def readFee (N : Nat) :=
  findFee N + extractBound N + (countFee N + kindFee N + 10) + 5

theorem read_steps (k : Nat) (i : Slot q) (len : t.log.length ≤ N) (views : ViewBound t.log N) :
    (read k i t).steps ≤ readFee N := by
  have low := find_steps k i len views
  cases yes : (find k i t).value with
  | none =>
    simp only [read,yes]
    unfold readFee
    omega
  | some a =>
    have ok := fits len views
    have mem : a.1 ∈ (records t.log).leaks :=
      List.mem_iff_getElem?.mpr ⟨_,(found yes).1⟩
    have paid : (pack (records t.log) t.dag k i a).steps ≤ countFee N + kindFee N + 10 :=
      Nat.add_le_add_right (Nat.add_le_add (count_steps i a ok mem)
        (kind_steps ok _ _ _ _ _ (ok.view _ mem))) _
    simp only [read,yes,extract_value]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add low (extract_steps len)) paid) (by decide : 2 ≤ 5)

theorem read_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ readFee (N z)) :=
  (((find_poly pn).add (extract_poly pn)).add
    (((count_poly pn).add (kind_poly pn)).add (PolyBound.const 10))).add (PolyBound.const 5)

def audit (k : Nat) (i : Slot q) (t : Transcript (User m)) : Tick Bool :=
  let res := find k i t
  let mark := Grow.marked i t
  ⟨mark.value && res.value.isSome,mark.steps+res.steps+2⟩

theorem audit_iff :
    EndFilter.scored (audit k i) k t ↔ short k i t := by
  simp only [EndFilter.scored,audit,short,Screen.Accept,Bool.and_eq_true,Grow.marked_iff,
    Option.isSome_iff_ne_none,ne_eq,none_iff,and_assoc]

def auditFee (N : Nat) := scanBound N 4 + scanBound N 4 + 1 + findFee N + 2

theorem audit_steps (k : Nat) (i : Slot q) (len : t.log.length ≤ N) (views : ViewBound t.log N) :
    (audit k i t).steps ≤ auditFee N := by
  have mark : (Grow.marked i t).steps ≤ scanBound N 4 + scanBound N 4 + 1 := by
    unfold Grow.marked Tick.both
    apply Nat.add_le_add_right _ 1
    apply Nat.add_le_add <;> apply Cost.someOf_steps len <;> exact fun _ _ ↦ le_rfl
  exact Nat.add_le_add_right (Nat.add_le_add mark (find_steps k i len views)) _

theorem audit_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ auditFee (N z)) :=
  let p := scan_poly pn (PolyBound.const 4)
  (((p.add p).add (PolyBound.const 1)).add (find_poly pn)).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock

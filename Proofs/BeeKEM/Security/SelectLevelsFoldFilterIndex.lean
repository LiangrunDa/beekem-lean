module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRenewDuo

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open TracePlan
open Cost (Tick ViewBound someOf someOf_steps scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits some_value)

namespace RosterTest

variable {i : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k N : Nat}
    {b : User m} {s : View} {R : Tables m} {a : Fin 3}

open Lottery.Audit (act stamp read act_value stamp_value read_value stampBound readBound
  stamp_steps read_steps reportBound report_poly)

def index (i : Slot q) (t : Transcript (User m)) (b : User m) : Tick (Option Nat) :=
  let prev := stamp t.dag t.log b i
  let op := read t.log (i.val+1)
  ⟨act b prev.value (i.val+1) op.value,prev.steps+op.steps+9⟩

theorem index_value (i : Slot q) (t : Transcript (User m)) (b : User m) :
    (index i t b).value = stamped i t b := by
  simp only [index,stamp_value,read_value,stamped,Roster.replay_event,Roster.stamp,act_value]

def initial (i : Slot q) (t : Transcript (User m)) (b : User m) : Tick Bool :=
  let cur := index i t b
  let op := read t.log (cur.value.getD 0 - 1)
  let yes := match cur.value with
    | none => false
    | some 0 => true
    | some (_+1) => match op.value with
      | some (.update _) => false
      | _ => true
  ⟨yes,cur.steps+op.steps+8⟩

theorem initial_iff : (initial i t b).value = true ↔ Sum.inl b ∈ roster i t := by
  have eq : Sum.inl b ∈ roster i t ↔
      (stamped i t b).isSome = true ∧ Roster.entry t.log ((stamped i t b).getD 0) = none := by
    simp only [roster,members,mem_image,mem_filter,mem_univ,true_and,TracePlan.address]
    constructor
    · rintro ⟨x,on,addr⟩
      cases hm : Roster.entry t.log ((stamped i t x).getD 0) with
      | some c => rw [hm,coordinate] at addr; contradiction
      | none =>
        rw [hm,coordinate] at addr
        obtain rfl := Sum.inl.inj addr
        exact ⟨on,hm⟩
    exact fun ⟨on,src⟩ ↦ ⟨b,on,by rw [src,coordinate]⟩
  rw [eq]
  simp only [initial,index_value,read_value]
  cases stamped i t b with
  | none => simp
  | some j =>
    cases j with
    | zero => simp [Roster.entry]
    | succ j =>
      simp only [Option.getD_some,Nat.add_sub_cancel,Roster.entry]
      cases Roster.eventAt t.log j with
      | none => simp
      | some ev => cases ev <;> simp

theorem initial_steps (len : t.log.length ≤ N) (i : Slot q) (b : User m) :
    (initial i t b).steps ≤ reportBound N q + readBound N + 8 :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
    (stamp_steps t.dag t.log b i len) (read_steps t.log _ len)) 9) (read_steps t.log _ len)) 8

end RosterTest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

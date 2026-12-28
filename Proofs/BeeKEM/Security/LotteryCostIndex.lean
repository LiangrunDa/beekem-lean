module

public import Proofs.BeeKEM.Security.LotteryCostProgram
public import Proofs.BeeKEM.Security.LotteryClear
public import Proofs.BeeKEM.Security.CostPositionDepth

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open Cost (Tick collect collect_value collect_steps collect_length someOf someOf_steps
  scanBound scan_poly scan_mono)
open Select.Meter (first_value first_steps)
open Meter.Log (some_value)

variable {U : Type} {N H : Nat} (qs : List (Query U))

def read (i : Nat) : Tick (Option (Roster.Event U)) :=
  let events := collect (fun a ↦ ⟨Roster.item a, 4⟩) qs
  let ev := Meter.first (fun e ↦ ⟨decide (e.1 = i), 2⟩) events.value
  ⟨ev.value.map Prod.snd, events.steps + ev.steps + 2⟩

theorem read_value (i : Nat) : (read qs i).value = Roster.eventAt qs i := by
  simp only [read, collect_value, first_value, Roster.eventAt, Roster.events]

def readBound (N : Nat) := scanBound N 4 + scanBound N 2 + 2

theorem read_steps (i : Nat) (len : qs.length ≤ N) : (read qs i).steps ≤ readBound N := by
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add
  · exact collect_steps len fun _ _ ↦ le_rfl
  exact first_steps ((collect_length _ _).trans len) fun _ _ ↦ le_rfl

variable [DecidableEq U] (x : U)

def act (prev : Option Nat) (i : Nat) : Option (Roster.Event U) → Option Nat
  | some (.add _ b) => if x = b ∧ prev = none then some (i+1) else prev
  | some (.remove _ b) => if x = b then none else prev
  | some (.update b) => if x = b ∧ prev ≠ none then some (i+1) else prev
  | none => prev

theorem act_value (z : Roster.Tags U) (i : Nat) :
    act x (z x) i (Roster.eventAt qs i) = Roster.push qs z i x := by
  cases eq : Roster.eventAt qs i with
  | none => simp [Roster.push, eq, act]
  | some ev =>
    cases ev <;> simp only [Roster.push, eq, act] <;> split_ifs <;> grind

def pass : List Nat → Option Nat → Tick (Option Nat)
  | [], prev => ⟨prev, 1⟩
  | i :: ids, prev =>
    let a := read qs i
    let rest := pass ids (act x prev i a.value)
    ⟨rest.value, a.steps + rest.steps + 8⟩

theorem pass_value (ids : List Nat) (z : Roster.Tags U) :
    (pass qs x ids (z x)).value = Roster.pass qs z ids x := by
  induction ids generalizing z with
  | nil => rfl
  | cons i ids ih =>
    simp only [pass, read_value, act_value]
    exact ih (Roster.push qs z i)

theorem pass_steps (ids : List Nat) (prev : Option Nat) (len : qs.length ≤ N) :
    (pass qs x ids prev).steps ≤ scanBound ids.length (readBound N + 7) := by
  induction ids generalizing prev with
  | nil => simp [pass, scanBound]
  | cons i ids ih =>
    have r := read_steps qs i len
    have s := ih (act x prev i (read qs i).value)
    simp only [pass, List.length_cons, scanBound, Nat.succ_mul] at s ⊢
    omega

def removed (ids : List Nat) : Tick Bool :=
  someOf ids fun i ↦
    let a := read qs i
    ⟨match a.value with
      | some (.remove _ b) => decide (x = b)
      | _ => false, a.steps + 4⟩

theorem removed_value (ids : List Nat) :
    (removed qs x ids).value = Roster.deleted qs ids x := by
  simp only [removed, some_value, read_value, Roster.deleted]
  rfl

def group (ids : List Nat) (prev : Option Nat) : Tick (Option Nat) :=
  let z := pass qs x ids prev
  let erase := removed qs x ids
  ⟨if erase.value then none else z.value, z.steps + erase.steps + 2⟩

theorem group_value (ids : List Nat) (z : Roster.Tags U) :
    (group qs x ids (z x)).value = Roster.batch qs z ids x := by
  simp only [group, pass_value, removed_value, Roster.batch]

def groupBound (N H : Nat) :=
  scanBound H (readBound N + 7) + scanBound H (readBound N + 4) + 2

theorem group_steps (ids : List Nat) (prev : Option Nat) (len : qs.length ≤ N)
    (limit : ids.length ≤ H) :
    (group qs x ids prev).steps ≤ groupBound N H := by
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add ((pass_steps qs x ids prev len).trans (scan_mono limit le_rfl))
  exact someOf_steps limit fun i _ ↦ Nat.add_le_add_right (read_steps qs i len) 4

theorem read_poly {N : Nat → Nat} (pn : PolyBound N) : PolyBound (fun z ↦ readBound (N z)) :=
  ((scan_poly pn (PolyBound.const 4)).add (scan_poly pn (PolyBound.const 2))).add (PolyBound.const 2)

theorem group_poly {N H : Nat → Nat} (pn : PolyBound N) (ph : PolyBound H) :
    PolyBound (fun z ↦ groupBound (N z) (H z)) :=
  let item := read_poly pn
  ((scan_poly ph (item.add (PolyBound.const 7))).add (scan_poly ph
    (item.add (PolyBound.const 4)))).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

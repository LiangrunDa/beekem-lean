module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterSchedule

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

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Counter

section One

variable {m q : Nat}

def scan (e : Event) (x : User m) : Nat → List (Query (User m)) → Tick Nat
  | 0, xs => tally x xs
  | _+1, [] => ⟨0,1⟩
  | d+1, r :: rs =>
    let u := scan e x (if e.test x r then d else d+1) rs
    ⟨u.value,u.steps+12⟩

theorem scan_value (e : Event) (x : User m) (d : Nat) (xs : List (Query (User m))) :
    (scan e x d xs).value = since e x d xs := by
  induction xs generalizing d with
  | nil => cases d <;> rfl
  | cons r rs ih =>
    cases d with
    | zero => exact tally_value _ _
    | succ d => rw [scan,since]; exact ih _

theorem scan_steps (e : Event) (x : User m) (d : Nat) (xs : List (Query (User m))) :
    (scan e x d xs).steps ≤ 12*xs.length+1 := by
  induction xs generalizing d with
  | nil => cases d <;> exact le_rfl
  | cons r rs ih =>
    cases d with
    | zero => rw [scan]; have h := tally_steps x (r::rs); omega
    | succ d =>
      rw [scan,List.length_cons]
      dsimp only
      have h := ih (if e.test x r then d else d+1)
      omega

def read (P : Plan m q) (xs : List (Query (User m))) : Tick (Fin 2) :=
  let z := Feature.splitLast xs
  match sender z.value.2 with
  | some x =>
    let rule := P.get x
    let a := scan rule.trigger x rule.hits.val xs
    ⟨if decide (rule.delay.val < a.value) then 1 else 0,z.steps+a.steps+m+15⟩
  | none => ⟨0,z.steps+5⟩

theorem read_value (P : Plan m q) (i : Wide.Slot q) (xs : List (Query (User m))) :
    (read P xs).value = (field P).get i xs := by
  simp only [read,Feature.splitLast_value,field]
  cases sender xs.getLast? with
  | none => rfl
  | some x =>
    dsimp only
    rw [scan_value]
    rfl

def program (P : Plan m q) : Feature.Program (field P) := ⟨fun _ ↦ read P,read_value P⟩

def price (m q : Nat) := 17*(q+1)+m+18

theorem within (P : Plan m q) : (program P).Within (price m q) := by
  intro i xs len _
  have h := Feature.splitLast_steps xs
  simp only [program,read,price]
  split
  · rename_i x _
    have b := scan_steps (P.get x).trigger x (P.get x).hits.val xs
    dsimp only
    omega
  dsimp only
  omega

end One

section Family

variable {m q : Nat → Nat}

abbrev Plans (m q : Nat → Nat) := Nat → ∀ z, Nat → Tick (Plan (m z) (q z))

def Cheap (C : Plans m q) : Prop :=
  ∃ p, PolyBound p ∧ ∀ j z k, 1 ≤ k → (C j z k).steps ≤ p z

def fixed (v : ∀ z, Nat → Plan (m z) (q z)) : Plans m q :=
  fun _ z k ↦ ⟨v z k,3*(m z+1)⟩

theorem fixed_cheap (pm : PolyBound m) (v : ∀ z, Nat → Plan (m z) (q z)) :
    Cheap (fixed v) :=
  ⟨_,(PolyBound.const 3).mul (pm.add (PolyBound.const 1)),fun _ _ _ _ ↦ le_rfl⟩

def flags (C : Plans m q) : Flags m q := fun j z k ↦ field (C j z k).value

def programs (C : Plans m q) : Programs (flags C) :=
  fun j z k ↦ ⟨program (C j z k).value,(C j z k).steps+2⟩

theorem price_poly (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ price (m z) (q z)) :=
  (((PolyBound.const 17).mul (pq.add (PolyBound.const 1))).add pm).add (PolyBound.const 18)

theorem timely {C : Plans m q} (pm : PolyBound m) (pq : PolyBound q)
    (cheap : Cheap C) : Timely (programs C) := by
  obtain ⟨p,pp,prep⟩ := cheap
  refine ⟨_,(pp.add (PolyBound.const 2)).add (price_poly pm pq),?_⟩
  intro j z k hk
  refine ⟨(Nat.add_le_add_right (prep j z k hk) 2).trans (Nat.le_add_right ..),?_⟩
  intro i xs length view
  exact (within (C j z k).value i xs length view).trans (Nat.le_add_left ..)

end Family

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

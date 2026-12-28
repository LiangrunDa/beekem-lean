module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryFixed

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

namespace Recovery

namespace Fixed

open Private.Window
open Sampling (Setup)
open Private (Original Tagged rawPlayer flexPlayer count protocol)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat}
    {σ : Nat → Type} {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q} {A : Original P bits m σ r}
    {T : Tagged P bits m q σ r}

variable {L : Nat → Nat}

abbrev Ends (q L : Nat → Nat) := Nat → ∀ z, Nat → Fin (L z) → Tick (Wide.Slot (q z))

def Limit (V : Ends q L) : Prop :=
  ∃ p, PolyBound p ∧ ∀ j z k s, 1 ≤ k → (V j z k s).steps ≤ p z

variable (E : Choices m q L) (V : Ends q L)

def direct (j z k : Nat) : Online (m z) (q z) (L z) where
  initial s := (rules E j z k s).initial (V j z k s).value.succ
  read s := (rules E j z k s).read (V j z k s).value.succ

def command (j z k : Nat) : Routine (direct E V j z k) where
  initial s x :=
    let p := compiled E j z k s
    let u := V j z k s
    let a := p.value.initial u.value.succ x
    ⟨a.value,p.steps+u.steps+a.steps+3⟩
  read s i xs :=
    let p := compiled E j z k s
    let u := V j z k s
    let a := p.value.read u.value.succ i xs
    ⟨a.value,p.steps+u.steps+a.steps+3⟩
  initial_value s x := (compiled E j z k s).value.initial_value (V j z k s).value.succ x
  read_value s i xs := (compiled E j z k s).value.read_value (V j z k s).value.succ i xs

def book (pos : ∀ z, 0 < L z) : Book m q L (fun _ ↦ 2) where
  positive := pos
  rows := direct E V
  field := plainFlags m q
  routine j z k := ⟨command E V j z k,1⟩
  read := plainPrograms m q

variable {E V} {pos : ∀ z, 0 < L z}

theorem fast (pm : PolyBound m) (budget : Budget E) (ends : Limit V) : (book E V pos).Fast := by
  obtain ⟨a,pa,entry⟩ := ready pm budget
  obtain ⟨u,pu,stop⟩ := ends
  refine ⟨_,_,PolyBound.const 1,((pa.add pu).add pa).add (PolyBound.const 3),?_⟩
  intro j z k hk
  refine ⟨show 1 ≤ a z + u z + a z + 3 by omega,le_rfl,?_,fun _ _ _ _ ↦ le_rfl⟩
  constructor
  · intro s x
    obtain ⟨init,run⟩ := entry j z k s hk
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add init (stop j z k s hk)) (run.initial (V j z k s).value.succ x)) 3
  intro s i xs length view
  obtain ⟨init,run⟩ := entry j z k s hk
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add init (stop j z k s hk)) (run.read (V j z k s).value.succ i xs length view)) 3

def Includes (E : Choices m q L) (V : Ends q L) (j z k : Nat) (t : Trace (m z)) : Prop :=
  ∃ s, AtCut (lower E j z k s) (early E j z k s) t ∧ Anchor (V j z k s).value t.log

def Runs (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (E : Choices m q L) (V : Ends q L) (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) ω,
    Includes E V j.val z k (Learning.Joint.run k (protocol S hh m q z) (f z) (X j.val z) ω false)

theorem Runs.all (ok : Runs hh S f r E V X) : (book E V pos).All hh S f r X := by
  intro z k hk le j ω
  obtain ⟨s,ok,hi⟩ := ok z k hk le j ω
  refine ⟨s,?_⟩
  have selected := last (F := every (m z) (q z)) (protocol S hh m q z) (f z) k ω
    (fun _ ↦ false) (X j.val z (Derived.tags ω.1)) k ok hi
  exact ⟨selected.initial,selected.row,selected.wallet⟩

def Policy (r : Nat → Nat) (E : Choices m q L) (V : Ends q L)
    (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) tags initial rs b,
    Check.Paths.Path (X j.val z tags (.inl (.ready initial))) rs b →
      Includes E V j.val z k (Quick.run none rs)

theorem Policy.runs (ok : Policy r E V X) : Runs hh S f r E V X := by
  intro z k hk le j ω
  let D := protocol S hh m q z
  let Y := X j.val z (Derived.tags ω.1)
  obtain ⟨rs,b,path,eq⟩ := Check.Paths.run D (f z) k ω.1 ω.2 (fun _ ↦ false) Y
  have yes := ok z k hk le j _ _ _ _ path
  change Includes E V j.val z k (Public.visible ((D.derived (f z)).game.run Y k
    (fun _ ↦ false) (ω.1,ω.2)))
  rw [eq,← Quick.run_eq]
  exact yes

def Raw (E : Choices m q L) (V : Ends q L) (A : Original P bits m σ r) : Prop :=
  Policy r E V (fun j z _ ↦ rawPlayer q A j z)

def Flex (E : Choices m q L) (V : Ends q L) (T : Tagged P bits m q σ r) : Prop :=
  Policy r E V (flexPlayer T)

theorem Raw.all (ok : Raw E V A) : (book E V pos).RawAll hh S r A := (Policy.runs ok).all
theorem Flex.all (ok : Flex E V T) : (book E V pos).FlexAll hh S r T := (Policy.runs ok).all

end Fixed

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

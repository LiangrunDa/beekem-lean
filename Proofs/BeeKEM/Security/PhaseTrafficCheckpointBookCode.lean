module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookFront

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

open Private.Window
open Sampling (Setup)
open Private (Original Tagged rawPlayer flexPlayer count protocol)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat}
    {σ : Nat → Type} {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q} {A : Original P bits m σ r}
    {T : Tagged P bits m q σ r}

abbrev Seeds (m : Nat → Nat) :=
  Nat → ∀ z, Nat → Tick (Vector Bool (m z+1))

def marks (E : Seeds m) (j z k : Nat) (x : User (m z)) : Bool :=
  (E j z k).value.get x

def Budget (E : Seeds m) : Prop :=
  ∃ p, PolyBound p ∧ ∀ j z k, 1 ≤ k → (E j z k).steps ≤ p z

def fixed (v : ∀ z, Nat → Vector Bool (m z+1)) : Seeds m :=
  fun _ z k ↦ ⟨v z k,m z+1⟩

theorem fixed_budget (pm : PolyBound m) (v : ∀ z, Nat → Vector Bool (m z+1)) :
    Budget (fixed v) := ⟨_,pm.add (PolyBound.const 1),fun _ _ _ _ ↦ le_rfl⟩

abbrev Flags (m q : Nat → Nat) :=
  Nat → ∀ z, Nat → Feature (m z) (q z) 2

abbrev Programs (F : Flags m q) :=
  ∀ j z k, Tick (Feature.Program (F j z k))

def Timely {F : Flags m q} (R : Programs F) :=
  ∃ p, PolyBound p ∧ ∀ j z k, 1 ≤ k →
    (R j z k).steps ≤ p z ∧ (R j z k).value.Within (p z)

def build (E : Seeds m) {F : Flags m q} (R : Programs F) :
    Book m q (fun z ↦ q z+2) (fun _ ↦ 2) where
  positive _ := Nat.succ_pos _
  rows j z k := table (q z) (marks E j z k)
  field := F
  routine j z k := ⟨routine (q z) (marks E j z k),(E j z k).steps + m z + 12⟩
  read := R

variable {E : Seeds m} {F : Flags m q} {R : Programs F}

theorem fast (pm : PolyBound m) (seed : Budget E) (run : Timely R) : (build E R).Fast := by
  obtain ⟨u,pu,init⟩ := seed
  obtain ⟨p,pp,fits⟩ := run
  refine ⟨p,_,pp,(pu.add pm).add (PolyBound.const 12),?_⟩
  intro j z k pos
  obtain ⟨a,b⟩ := fits j z k pos
  have start := init j z k pos
  refine ⟨Nat.add_le_add_right (Nat.add_le_add_right start _) _,a,?_,b⟩
  have ok := within (q z) (marks E j z k)
  have bound : m z + 12 ≤ u z + m z + 12 := Nat.add_le_add_right (Nat.le_add_left ..) _
  exact ⟨fun i x ↦ (ok.initial i x).trans bound,fun i s xs len v ↦ (ok.read i s xs len v).trans bound⟩

abbrev plainFlags (m q : Nat → Nat) : Flags m q := fun _ ↦ plain m q

def plainPrograms (m q : Nat → Nat) : Programs (plainFlags m q) :=
  fun _ ↦ plainCode m q

theorem timely (m q : Nat → Nat) : Timely (plainPrograms m q) :=
  ⟨_,PolyBound.const 1,fun _ _ _ _ ↦ ⟨le_rfl,fun _ _ _ _ ↦ le_rfl⟩⟩

def book (q : Nat → Nat) (E : Seeds m) := build E (plainPrograms m q)

theorem book_fast (q : Nat → Nat) (pm : PolyBound m) (seed : Budget E) : (book q E).Fast :=
  fast pm seed (timely m q)

def Policy (r : Nat → Nat) (E : Seeds m) (F : Flags m q)
    (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) tags,
    Check.Allowed (F j.val z k) (marks E j.val z k) (X j.val z tags)

theorem Policy.all (ok : Policy r E F X)
    (go : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) ω,
      Previous (F j.val z k) (Learning.Joint.run k (protocol S hh m q z) (f z) (X j.val z) ω false)) :
    (build E R).All hh S f r X := by
  intro z k pos le j ω
  let D := protocol S hh m q z
  let B := X j.val z (Derived.tags ω.1)
  exact last_run D (f z) k ω (fun _ ↦ false) B k
    ((ok z k pos le j _).steps D (f z) k _ ω) (go z k pos le j ω)

theorem Policy.every (ok : Policy r E (plainFlags m q) X) :
    (book q E).All hh S f r X :=
  ok.all (R := plainPrograms m q) (fun _ _ _ _ _ _ ↦ Previous.plain _)

def Raw (q : Nat → Nat) (E : Seeds m) (A : Original P bits m σ r) : Prop :=
  Policy r E (plainFlags m q) (fun j z _ ↦ rawPlayer q A j z)

def Flex (E : Seeds m) (T : Tagged P bits m q σ r) : Prop :=
  Policy r E (plainFlags m q) (flexPlayer T)

theorem Raw.all (ok : Raw q E A) : (book q E).RawAll hh S r A := Policy.every ok
theorem Flex.all (ok : Flex E T) : (book q E).FlexAll hh S r T := Policy.every ok

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

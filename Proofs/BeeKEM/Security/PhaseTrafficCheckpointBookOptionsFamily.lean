module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookOptions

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

namespace Options

open Private.Window
open Sampling (Setup)
open Private (Original Tagged rawPlayer flexPlayer count protocol)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat}
    {σ : Nat → Type} {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q} {A : Original P bits m σ r}
    {T : Tagged P bits m q σ r}

variable {L B : Nat → Nat}

abbrev Rules (m q L B : Nat → Nat) :=
  Nat → ∀ z, Nat → Fin (L z) → Online (m z) (q z) (B z)

abbrev Codes (D : Rules m q L B) :=
  ∀ j z k a, Tick (Routine (D j z k a))

def Ready {D : Rules m q L B} (U : Codes D) : Prop :=
  ∃ p, PolyBound p ∧ ∀ j z k a, 1 ≤ k →
    (U j z k a).steps ≤ p z ∧ (U j z k a).value.Within (p z)

def assemble (pos : ∀ z, 0 < L z) (base : ∀ z, 0 < B z)
    {D : Rules m q L B} (U : Codes D) {F : Flags m q} (R : Programs F) :
    Book m q (fun z ↦ L z * B z) (fun _ ↦ 2) where
  positive z := Nat.mul_pos (pos z) (base z)
  rows j z k := merge (D j z k)
  field := F
  routine j z k := ⟨commands (U j z k),1⟩
  read := R

variable {D : Rules m q L B} {U : Codes D}
    {F : Flags m q} {R : Programs F} {pos : ∀ z, 0 < L z} {base : ∀ z, 0 < B z}

theorem assemble_fast (prep : Ready U) (run : Timely R) : (assemble pos base U R).Fast := by
  obtain ⟨a,pa,ok⟩ := prep
  obtain ⟨p,pp,fit⟩ := run
  refine ⟨p,_,pp,(pa.add pa).add (PolyBound.const 4),?_⟩
  intro j z k hk
  have h := fun s ↦ ok j z k s hk
  exact ⟨(show 1 ≤ a z + a z + 4 by omega),(fit j z k hk).1,
    commands_within (fun s ↦ (h s).1) (fun s ↦ (h s).2),(fit j z k hk).2⟩

theorem assemble_all
    (good : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) ω,
      let t := Learning.Joint.run k (protocol S hh m q z) (f z) (X j.val z) ω false
      ∃ a b, Between (F j.val z k) k (D j.val z k a) b (Last.front k t)) :
    (assemble pos base U R).All hh S f r X := by
  intro z k hk le j ω
  obtain ⟨s,hit⟩ := good z k hk le j ω
  exact join (s := s) hit

abbrev Choices (m L : Nat → Nat) :=
  Nat → ∀ z, Nat → Fin (L z) → Tick (Vector Bool (m z+1))

def marks (E : Choices m L) (j z k : Nat) (s : Fin (L z)) (x : User (m z)) : Bool :=
  (E j z k s).value.get x

def Budget (E : Choices m L) : Prop :=
  ∃ p, PolyBound p ∧ ∀ j z k s, 1 ≤ k → (E j z k s).steps ≤ p z

def rules (q : Nat → Nat) (E : Choices m L) : Rules m q L (fun z ↦ q z+2) :=
  fun j z k s ↦ table (q z) (marks E j z k s)

def compiled (q : Nat → Nat) (E : Choices m L) : Codes (rules q E) :=
  fun j z k s ↦ ⟨routine (q z) (marks E j z k s),(E j z k s).steps + m z + 12⟩

variable {E : Choices m L}

theorem ready (q : Nat → Nat) (pm : PolyBound m) (init : Budget E) :
    Ready (compiled q E) := by
  obtain ⟨a,pa,ok⟩ := init
  refine ⟨_,(pa.add pm).add (PolyBound.const 12),?_⟩
  intro j z k s hk
  have le : m z+12 ≤ a z + m z + 12 := Nat.add_le_add_right (Nat.le_add_left ..) _
  have run := within (q z) (marks E j z k s)
  exact ⟨Nat.add_le_add_right (Nat.add_le_add_right (ok j z k s hk) _) _,
    fun i x ↦ (run.initial i x).trans le,fun i v xs len views ↦ (run.read i v xs len views).trans le⟩

def book (q : Nat → Nat) (pos : ∀ z, 0 < L z) (E : Choices m L) :=
  assemble pos (fun z ↦ Nat.succ_pos (q z+1)) (compiled q E) (plainPrograms m q)

theorem fast (pm : PolyBound m) (init : Budget E) : (book q pos E).Fast :=
  assemble_fast (ready q pm init) (timely m q)

theorem width (pl : PolyBound L) (pq : PolyBound q) :
    PolyBound (fun z ↦ L z * (q z + 2)) :=
  pl.mul (pq.add (PolyBound.const 2))

open Check.Paths (Path verifyList)

def Policy (r : Nat → Nat) (E : Choices m L) (F : Flags m q)
    (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) tags initial rs b,
    Path (X j.val z tags (.inl (.ready initial))) rs b →
      ∃ s, verifyList (F j.val z k) (marks E j.val z k s) rs = true

theorem Policy.all (ok : Policy r E F X)
    (go : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) ω,
      Previous (F j.val z k) (Learning.Joint.run k (protocol S hh m q z) (f z) (X j.val z) ω false)) :
    (assemble pos (fun z ↦ Nat.succ_pos (q z+1)) (compiled q E) R).All hh S f r X := by
  apply assemble_all
  intro z k hk le j ω
  let D := protocol S hh m q z
  let Y := X j.val z (Derived.tags ω.1)
  obtain ⟨rs,b,path,eq⟩ := Check.Paths.run D (f z) k ω.1 ω.2 (fun _ ↦ false) Y
  obtain ⟨s,yes⟩ := ok z k hk le j _ _ _ _ path
  refine ⟨s,last_run D (f z) k ω (fun _ ↦ false) Y k ?_ (go z k hk le j ω)⟩
  rw [show ω = (ω.1,ω.2) from rfl,eq]
  exact verified yes

theorem Policy.every (ok : Policy r E (plainFlags m q) X) :
    (book q pos E).All hh S f r X :=
  ok.all (R := plainPrograms m q) (fun _ _ _ _ _ _ ↦ Previous.plain _)

def Raw (q : Nat → Nat) (E : Choices m L) (A : Original P bits m σ r) : Prop :=
  Policy r E (plainFlags m q) (fun j z _ ↦ rawPlayer q A j z)

def Flex (E : Choices m L) (T : Tagged P bits m q σ r) : Prop :=
  Policy r E (plainFlags m q) (flexPlayer T)

theorem Raw.all (ok : Raw q E A) : (book q pos E).RawAll hh S r A := Policy.every ok
theorem Flex.all (ok : Flex E T) : (book q pos E).FlexAll hh S r T := Policy.every ok

end Options

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

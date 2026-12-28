module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDrawAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Personal

open LayerCuts (cut cuts mem_cuts)
variable {s H U V : Finset (User m)} {B C : Table m q} {w : Nat}

def bars (i : Slot q) (t : Transcript (User m)) (x : User m) : Separator.Row q :=
  univ.filter fun j ↦ last i t x = j.val+1

def reads (k : Nat) (i : Slot q) (t : Transcript (User m)) (x : User m) : Separator.Row q :=
  univ.filter fun j ↦ due k i t x j = true

theorem bar_iff : j ∈ bars i t x ↔ last i t x = j.val+1 := by simp [bars]

theorem read_iff : j ∈ reads k i t x ↔ due k i t x j = true := by simp [reads]

theorem separate (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) (x : User m) :
    Disjoint (bars i t x) (reads k i t x) :=
  disjoint_left.mpr fun _ l r ↦ due_not_last log hit (read_iff.mp r) (bar_iff.mp l)

theorem singleton (yes : x ∈ keepers i t) : (bars i t x).card = 1 := by
  obtain ⟨j,eq⟩ := keeper_iff.mp yes
  refine card_eq_one.mpr ⟨j,?_⟩
  ext a
  rw [mem_singleton,bar_iff,eq]
  exact ⟨fun h ↦ Fin.ext (Nat.succ.inj h).symm,fun h ↦ h ▸ rfl⟩

def charge (k : Nat) (i : Slot q) (t : Transcript (User m)) (x : User m) :=
  ((bars i t x).card + (reads k i t x).card + 1) * Separator.fee (bars i t x) (reads k i t x)

theorem charge_eq (yes : x ∈ keepers i t) :
    charge k i t x = ((reads k i t x).card+2) * ((reads k i t x).card+1) := by
  rw [charge,Separator.fee,singleton yes,Nat.choose_one_right,add_comm 1]

def bill (H : Finset (User m)) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ∏ x ∈ H, charge k i t x

abbrev Perms (m q : Nat) := User m → Separator.Order (q+1)

def table (r : Perms m q) : Table m q := fun x j ↦ decide (j ∈ cut (r x))

def works (H : Finset (User m)) (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    Finset (Perms m q) :=
  Fintype.piFinset fun x ↦ if x ∈ H then cuts (bars i t x) (reads k i t x) else univ

theorem right {r : Perms m q} (good : r ∈ works H k i t) (yes : x ∈ H) :
    RightAt (table r) k i t x := by
  have mem := Fintype.mem_piFinset.mp good x
  rw [ite_eq_left yes] at mem
  obtain ⟨inside,away⟩ := mem_cuts.mp mem
  exact ⟨fun _ eq ↦ decide_eq_true (inside (bar_iff.mpr eq)),
    fun _ h ↦ decide_eq_false fun sep ↦ disjoint_left.mp away sep (read_iff.mpr h)⟩

end Personal

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

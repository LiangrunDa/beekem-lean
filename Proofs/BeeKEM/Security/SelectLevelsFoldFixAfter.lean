module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFixExtend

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

variable {s : Finset (User m)} {M : Finset (Slot q)}

noncomputable def protectAfter (s : Finset (User m)) (i : Slot q) (t : Transcript (User m)) :
    Finset (Slot q) := by
  classical
  exact univ.filter fun j ↦ ∃ x ∉ s, last i t x = j.val+1

def readAfter (s : Finset (User m)) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  univ.filter fun j ↦ ∃ x ∉ s, due k i t x j = true

theorem protect_mem :
    j ∈ protectAfter s i t ↔ ∃ x ∉ s, last i t x = j.val+1 := by
  classical
  simp only [protectAfter,mem_filter,mem_univ,true_and]

theorem read_mem :
    j ∈ readAfter s k i t ↔ ∃ x ∉ s, due k i t x j = true := by
  simp only [readAfter,mem_filter,mem_univ,true_and]

theorem protect_le : protectAfter s i t ⊆ FilterBook.bar i t := by
  intro j yes
  obtain ⟨x,_,eq⟩ := protect_mem.mp yes
  exact FilterBook.mem_bar.mpr ⟨x,eq⟩

theorem read_le : readAfter s k i t ⊆ FilterBook.need k i t := by
  intro j yes
  obtain ⟨x,_,ok⟩ := read_mem.mp yes
  obtain ⟨le,s',leak⟩ := due_iff.mp ok
  exact FilterBook.mem_need.mpr ⟨le,x,s',leak⟩

theorem protect_empty : protectAfter ∅ i t = FilterBook.bar i t := by
  ext j
  simp only [protect_mem,FilterBook.mem_bar,notMem_empty,not_false_eq_true,true_and,last]

theorem read_empty : readAfter ∅ k i t = FilterBook.need k i t := by
  apply Subset.antisymm read_le
  intro j yes
  obtain ⟨le,x,s',leak⟩ := FilterBook.mem_need.mp yes
  exact read_mem.mpr ⟨x,notMem_empty _,due_iff.mpr ⟨le,s',leak⟩⟩

noncomputable def afterFee (s : Finset (User m)) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Separator.fee (protectAfter s i t) (readAfter s k i t)

theorem fee_empty : afterFee ∅ k i t = FilterBook.price k i t := by
  rw [afterFee,protect_empty,read_empty,FilterBook.price]

def flat (m : Nat) (M : Finset (Slot q)) : Table m q := fun _ j ↦ decide (j ∈ M)

theorem flat_iff :
    defects (flat m M) k i t ⊆ s ↔ protectAfter s i t ⊆ M ∧ Disjoint M (readAfter s k i t) := by
  rw [distance,disjoint_left]
  constructor
  · intro ok
    constructor
    · intro j mem
      obtain ⟨x,no,eq⟩ := protect_mem.mp mem
      exact of_decide_eq_true ((ok x no).1 j eq)
    intro j inside mem
    obtain ⟨x,no,debt⟩ := read_mem.mp mem
    exact of_decide_eq_false ((ok x no).2 j debt) inside
  rintro ⟨yes,no⟩ x free
  exact ⟨fun _ eq ↦ decide_eq_true (yes (protect_mem.mpr ⟨x,free,eq⟩)),
    fun _ debt ↦ decide_eq_false fun mem ↦ no mem (read_mem.mpr ⟨x,free,debt⟩)⟩

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

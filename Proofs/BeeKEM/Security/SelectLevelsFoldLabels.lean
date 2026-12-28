module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoliciesAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

abbrev Signal (N : Nat) := User N × Bool

def Signal.apply (y : Signal N) (T : Finset (User N)) := if y.1 ∈ T then !y.2 else y.2

theorem Signal.apply_iff (y : Signal N) (T : Finset (User N)) (b : Bool) :
    Signal.apply y T = b ↔ (y.1 ∈ T ↔ y.2 ≠ b) := by
  rcases y with ⟨r,u⟩
  cases u <;> cases b <;> simp [Signal.apply]

section

variable {α : Type} (f : α → Signal N) (A B : Finset α)

def changeSet :=
  ((A.filter fun c ↦ (f c).2 = false).image fun c ↦ (f c).1) ∪
    ((B.filter fun c ↦ (f c).2 = true).image fun c ↦ (f c).1)

theorem change_iff {y : User N} : y ∈ changeSet f A B ↔
    (∃ c ∈ A, (f c).2 = false ∧ (f c).1 = y) ∨
    ∃ c ∈ B, (f c).2 = true ∧ (f c).1 = y := by
  simp only [changeSet,mem_union,mem_image,mem_filter,and_assoc]

theorem set_iff (T : Finset (User N)) :
    ((∀ c ∈ A, Signal.apply (f c) T = true) ∧ (∀ c ∈ B, Signal.apply (f c) T = false)) ↔
      changeSet f A B ⊆ T ∧ Disjoint T (changeSet f B A) := by
  simp only [Signal.apply_iff,disjoint_left]
  constructor
  · rintro ⟨yes,no⟩
    constructor
    · intro y mem
      rcases (change_iff f A B).mp mem with ⟨c,hc,v,rfl⟩ | ⟨c,hc,v,rfl⟩
      · exact (yes _ hc).mpr (by simp [v])
      exact (no _ hc).mpr (by simp [v])
    intro y mem off
    rcases (change_iff f B A).mp off with ⟨c,hc,v,rfl⟩ | ⟨c,hc,v,rfl⟩
    · exact (no _ hc).mp mem v
    exact (yes _ hc).mp mem v
  rintro ⟨cover,away⟩
  constructor
  · intro c hc
    exact ⟨fun on high ↦ away on ((change_iff f B A).mpr (Or.inr ⟨c,hc,high,rfl⟩)),
      fun low ↦ cover ((change_iff f A B).mpr (Or.inl ⟨c,hc,Bool.eq_false_iff.mpr low,rfl⟩))⟩
  intro c hc
  exact ⟨fun on low ↦ away on ((change_iff f B A).mpr (Or.inl ⟨c,hc,low,rfl⟩)),
    fun high ↦ cover ((change_iff f A B).mpr (Or.inr ⟨c,hc,by simpa using high,rfl⟩))⟩

theorem all_labels [DecidableEq α] :
    changeSet f A B ∪ changeSet f B A = (A ∪ B).image (fun c ↦ (f c).1) := by
  ext y
  rw [mem_union,change_iff,change_iff,mem_image]
  constructor
  · rintro ((⟨c,hc,_,rfl⟩|⟨c,hc,_,rfl⟩)|(⟨c,hc,_,rfl⟩|⟨c,hc,_,rfl⟩))
    all_goals exact ⟨c,mem_union.mpr (by first | exact Or.inl hc | exact Or.inr hc),rfl⟩
  rintro ⟨c,hc,rfl⟩
  rcases mem_union.mp hc with mem|mem <;> cases v : (f c).2
  · exact .inl (.inl ⟨c,mem,v,rfl⟩)
  · exact .inr (.inr ⟨c,mem,v,rfl⟩)
  · exact .inr (.inl ⟨c,mem,v,rfl⟩)
  exact .inl (.inr ⟨c,mem,v,rfl⟩)

end

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

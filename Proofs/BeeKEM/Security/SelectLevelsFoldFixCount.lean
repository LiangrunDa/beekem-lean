module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreAll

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

def RightAt (B : Table m q) (k : Nat) (i : Slot q) (t : Transcript (User m)) (x : User m) : Prop :=
  (∀ j, last i t x = j.val+1 → B x j = true) ∧ ∀ j, due k i t x j = true → B x j = false

noncomputable def defects (B : Table m q) (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    Finset (User m) := by
  classical
  exact univ.filter fun x ↦ ¬ RightAt B k i t x

variable {B : Table m q} {w : Note m q R}

theorem sound_at : x ∉ defects B k i t ↔ RightAt B k i t x := by
  classical
  simp only [defects,mem_filter,mem_univ,true_and,not_not]

theorem all_right : Matches B k i t ↔ ∀ x, RightAt B k i t x :=
  ⟨fun good x ↦ ⟨good.1 x,good.2 x⟩,fun good ↦ ⟨fun x ↦ (good x).1,fun x ↦ (good x).2⟩⟩

def mentioned (w : Note m q R) := univ.image (fun a ↦ (w a).1)

def patch (B : Table m q) (w : Note m q R) : Table m q :=
  fun x ↦ if x ∈ mentioned w then policy w x else B x

theorem changes (good : Matches (patch B w) k i t) :
    defects B k i t ⊆ mentioned w := by
  intro x bad
  by_contra no
  refine (show x ∉ defects B k i t from ?_) bad
  rw [sound_at]
  have ok := all_right.mp good x
  simpa only [RightAt,patch,ite_eq_right no] using ok

theorem repair_iff (B : Table m q) (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) :
    (∃ w : Note m q R, Matches (patch B w) k i t) ↔ (defects B k i t).card ≤ R := by
  constructor
  · rintro ⟨w,ok⟩
    exact (card_le_card (changes ok)).trans
      (card_image_le.trans (by rw [card_univ,Fintype.card_fin]))
  intro le
  let g := fun x ↦ (x,Reserve.plan i t x)
  obtain ⟨w,labels,each⟩ := RunBook.pack (defects B k i t) g (g 0) le
  refine ⟨w,all_right.mpr fun x ↦ ?_⟩
  by_cases named : x ∈ mentioned w
  · have same (a : Fin R) (eq : (w a).1 = x) : w a = g x := by
      have valid : ∃ y, w a = g y := by
        rcases labels a with blank|⟨y,_,label⟩
        · exact ⟨0,blank⟩
        exact ⟨y,label⟩
      obtain ⟨y,label⟩ := valid
      rw [label] at eq ⊢
      change y = x at eq
      rw [eq]
    simp only [RightAt,patch,ite_eq_left named]
    refine ⟨fun j eq ↦ decide_eq_true ?_,fun j debt ↦ Bool.eq_false_iff.mpr ?_⟩
    · intro a who
      rw [same a who]
      exact eq
    intro skip
    obtain ⟨a,_,who⟩ := mem_image.mp named
    have kept := of_decide_eq_true skip a who
    rw [same a who] at kept
    exact due_not_last log hit debt kept
  have ok : x ∉ defects B k i t := by
    intro bad
    obtain ⟨a,eq⟩ := each x bad
    exact named (mem_image.mpr ⟨a,mem_univ _,by rw [eq]⟩)
  simpa only [RightAt,patch,ite_eq_right named] using sound_at.mp ok

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

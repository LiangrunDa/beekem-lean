module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignBuild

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

namespace Branch

variable {d : Nat} {g : Request m q} {a : Axis m q} {v : Bool}
    {live : Event m → Prop} {p : Event m} {M : ArrayAt m q}

namespace Cells

variable {r s : Event m} {f : Axis m q → Prop}

open Family.Spot (Additive)
open Storage.Many (All)
variable {F : Event m → ℝ} {τ : ℝ} {sgn : Bool}

def oriented (v : Bool) (F : Event m → ℝ) (p : Event m) :=
  if v then F p else - F p

theorem oriented_add (add : Additive F) (v : Bool) : Additive (oriented v F) := by
  constructor
  · simp [oriented,add.1]
  intro p s apart
  simp only [oriented,add.2 p s apart]
  split
  · rfl
  exact neg_add _ _

theorem partition {I : Type} [Fintype I] {e : I → Event m}
    (add : Additive F) (uniq : Unique e) :
    F (fun t ↦ ∃ j, e j t) = ∑ j, F (e j) := by
  classical
  suffices h : ∀ J : Finset I, F (fun t ↦ ∃ j ∈ J, e j t) = ∑ j ∈ J, F (e j) by
    simpa only [mem_univ,true_and] using h univ
  intro J
  induction J using Finset.induction_on with
  | empty => simp [add.1]
  | @insert j J no ih =>
    simp only [exists_mem_insert,sum_insert no]
    rw [add.2 (e j) (fun t ↦ ∃ i ∈ J, e i t) ?_,ih]
    rintro t ⟨i,mem,left⟩ right
    exact no (uniq t i j left right ▸ mem)

theorem total {I : Type} [Fintype I] {e : I → Event m} (add : Additive F)
    (uniq : Unique e) (split : ∀ t, p t ↔ ∃ j, e j t)
    (low : ∀ j, F (e j) ≤ τ) :
    F p ≤ Fintype.card I * τ := by
  rw [show p = fun t ↦ ∃ j, e j t from funext fun t ↦ propext (split t),partition add uniq]
  refine (sum_le_sum fun j _ ↦ low j).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]

def missed (B : Fin N → Table m q) (k : Nat) (i : Slot q) : Event m :=
  fun t ↦ Screen.Accept k i.val t ∧ ¬ ∃ j, Matches (B j) k i t

def initial (B : Fin N → Table m q) (k : Nat) (i : Slot q) : Event m :=
  fun t ↦ Timing.Actual t.dag t.log ∧ First (missed B k) i t

theorem unique_initial (B : Fin N → Table m q) (k : Nat) : Unique (initial B k) :=
  fun _ _ _ l r ↦ unique_first l.2 r.2

theorem initial_iff (B : Fin N → Table m q) (k : Nat) (t : Transcript (User m)) :
    (Timing.Actual t.dag t.log ∧ Game.Accept k true t ∧ ¬ All B k t) ↔
      ∃ i, initial B k i t := by
  constructor
  · rintro ⟨log,yes,no⟩
    rw [All] at no
    push Not at no
    obtain ⟨i,mark,miss⟩ := no
    obtain ⟨j,pass⟩ := exists_first (missed B k) (t := t) ⟨i,⟨yes,mark⟩,not_exists.mpr miss⟩
    exact ⟨j,log,pass⟩
  rintro ⟨i,log,first⟩
  exact ⟨log,first.1.1.1,fun ok ↦ first.1.2 (ok i first.1.1.2)⟩

end Cells

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

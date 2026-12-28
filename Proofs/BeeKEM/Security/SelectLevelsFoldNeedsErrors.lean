module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsFull

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Finset
open Storage (rows due due_iff)
open TracePlan (required)
variable {a b : Slot q} {x y : User m} {B : Storage.Table m q}
    {M : Profile m (Reserve.big m q)} {N L : Nat}

variable {C : Storage.Table m q} {s : Finset (Slot q)}
    {F : Fin N → Storage.Table m q}

def Wrong (B : Storage.Table m q) (h k : Nat) (i : Slot q) (t : Transcript (User m)) (a : Slot q) :=
  (∃ x, Hold h i t x a ∧ B x a = false) ∨ (∃ x, due k i t x a = true ∧ B x a = true)

noncomputable def errors (B : Storage.Table m q) (h k : Nat) (i : Slot q)
    (t : Transcript (User m)) : Finset (Slot q) := by
  classical
  exact univ.filter fun a ↦ a < i ∧ Wrong B h k i t a

theorem mem_errors : a ∈ errors B h k i t ↔ a < i ∧ Wrong B h k i t a := by
  classical
  simp only [errors,mem_filter,mem_univ,true_and]

def preset (B : Storage.Table m q) (i : Slot q) : Storage.Table m q :=
  fun x a ↦ if a < i then B x a else true

theorem preset_iff (pos : 0 < h) (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) :
    Works (preset B i) h k i t ↔ Free h i t ∧ errors B h k i t = ∅ := by
  rw [works_iff pos]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨on,off⟩
    apply eq_empty_of_forall_notMem
    intro a mem
    obtain ⟨lt,bad⟩ := mem_errors.mp mem
    rcases bad with ⟨x,keep,no⟩ | ⟨x,read,no⟩
    · have yes := on x a keep
      simp only [preset,lt,ite_true,no] at yes
      contradiction
    have yes := off x a read
    simp only [preset,lt,ite_true,no] at yes
    contradiction
  intro none
  have ok (a : Slot q) (lt : a < i) (bad : Wrong B h k i t a) : False :=
    notMem_empty a (none ▸ mem_errors.mpr ⟨lt,bad⟩ : a ∈ (∅ : Finset (Slot q)))
  constructor
  · intro x a keep
    by_cases lt : a < i
    · rw [preset,ite_eq_left lt]
      exact Bool.eq_true_of_not_eq_false fun no ↦ ok a lt (.inl ⟨x,keep,no⟩)
    exact ite_eq_right lt
  intro x a read
  have lt := must_precede log hit read
  rw [preset,ite_eq_left lt]
  exact Bool.eq_false_iff.mpr fun no ↦ ok a lt (.inr ⟨x,read,no⟩)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

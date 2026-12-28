module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPlans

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

namespace Greedy

variable {α β : Type} {p : α → Prop} {f : α → β} {ok : β → α → Prop}

def Repeats (n : Nat) (p : α → Prop) (R : α → α → Prop) : Prop :=
  ∀ xs : Fin (n+1) → α, (∀ i, p (xs i)) → ∃ i j, i < j ∧ R (xs i) (xs j)

theorem tail {x : α} (yes : p x)
    (hit : Repeats (n+1) p (fun a ↦ ok (f a))) :
    Repeats n (fun y ↦ p y ∧ ¬ ok (f x) y) (fun a ↦ ok (f a)) := by
  intro xs all
  have valid : ∀ i, p (Fin.cons (α := fun _ ↦ α) x xs i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact yes
    | succ i => simpa only [Fin.cons_succ] using (all i).1
  obtain ⟨i,j,lt,good⟩ := hit (Fin.cons (α := fun _ ↦ α) x xs) valid
  cases j using Fin.cases with
  | zero => exact (Fin.not_lt_zero i lt).elim
  | succ j =>
    cases i using Fin.cases with
    | zero => exact ((all j).2 (by simpa only [Fin.cons_zero,Fin.cons_succ] using good)).elim
    | succ i => exact ⟨i,j,Fin.succ_lt_succ_iff.mp lt,by simpa only [Fin.cons_succ] using good⟩

theorem choose (fallback : β) (hit : Repeats n p (fun a ↦ ok (f a))) :
    ∃ g : Fin n → β, (∀ i, g i = fallback ∨ ∃ x, p x ∧ g i = f x) ∧
      ∀ x, p x → ∃ i, ok (g i) x := by
  induction n generalizing p with
  | zero =>
    refine ⟨Fin.elim0,fun i ↦ Fin.elim0 i,?_⟩
    intro x yes
    obtain ⟨i,j,lt,_⟩ := hit (fun _ ↦ x) (fun _ ↦ yes)
    exact (lt.ne (Fin.ext (by omega))).elim
  | succ n ih =>
    by_cases nonempty : ∃ x, p x
    · obtain ⟨x,yes⟩ := nonempty
      obtain ⟨g,source,used⟩ := ih (tail yes hit)
      refine ⟨Fin.cons (f x) g,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact .inr ⟨x,yes,rfl⟩
        | succ j =>
          rw [Fin.cons_succ]
          exact (source j).imp_right fun ⟨y,good,eq⟩ ↦ ⟨y,good.1,eq⟩
      intro y py
      by_cases good : ok (f x) y
      · exact ⟨0,good⟩
      obtain ⟨i,valid⟩ := used y ⟨py,good⟩
      exact ⟨i.succ,by rwa [Fin.cons_succ]⟩
    exact ⟨fun _ ↦ fallback,fun _ ↦ .inl rfl,fun x yes ↦ (nonempty ⟨x,yes⟩).elim⟩

end Greedy

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

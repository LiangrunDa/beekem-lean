module

public import Proofs.BeeKEM.Security.SelectLevelsGrowValidity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Grow

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound)
open Evidence (Allows Valid Stronger)
open TracePlan (Contains)

variable {E : Evidence m q h} {M N : Profile m q} {i j : Slot q} {k u d r : Nat}
    {t : Transcript (User m)} {hh : 0 < h}

def best (B : Nat → Tick Bool) : Nat → Tick Nat
  | 0 => ⟨0,1⟩
  | n+1 =>
    let prior := best B n
    let current := B (n+1)
    ⟨if current.value then n+1 else prior.value,prior.steps + (current.steps + 4)⟩

theorem best_spec (B : Nat → Tick Bool) (base : (B 0).value = true) (n : Nat) :
    (best B n).value ≤ n ∧ (B (best B n).value).value = true ∧
    ∀ d, d ≤ n → (B d).value = true → d ≤ (best B n).value := by
  induction n with
  | zero => exact ⟨le_rfl,base,fun _ le _ ↦ le⟩
  | succ n ih =>
    simp only [best]
    split
    next yes => exact ⟨le_rfl,yes,fun _ le _ ↦ le⟩
    next no =>
      refine ⟨ih.1.trans (Nat.le_succ n),ih.2.1,fun d le passed ↦ ih.2.2 d ?_ passed⟩
      have ne : d ≠ n+1 := fun eq ↦ no (eq ▸ passed)
      omega

theorem best_steps {B : Nat → Tick Bool} (small : ∀ d, (B d).steps ≤ u) (n : Nat) :
    (best B n).steps ≤ 1 + n * (u + 4) := by
  induction n with
  | zero => simp [best]
  | succ n ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add ih (Nat.add_le_add_right (small _) _)

abbrev Checks (m q : Nat) := Profile m q → Tick Bool

def Reads (E : Evidence m q h) (F : Checks m q) : Prop :=
  ∀ M, (F M).value = true ↔ E.Valid M

def trial (F : Checks m q) (M : Profile m q) (i : Slot q) (d : Nat) : Tick Bool :=
  let tested := F (change M i d)
  ⟨tested.value,tested.steps + (q+5)⟩

def advance (F : Checks m q) (M : Profile m q) (i : Slot q) (h : Nat) : Tick (Profile m q) :=
  let b := best (trial F M i) h
  ⟨change M i b.value,b.steps + (q+5)⟩

variable {F : Checks m q}

theorem advance_value (ok : Reads E F) (i : Slot q) :
    (advance F (E.fill i.val) i h).value = E.put i (E.fill i.val) := by
  let B := trial F (E.fill i.val) i
  have test (d : Nat) : (B d).value = true ↔ E.Allows i (E.fill i.val) d :=
    (ok _).trans (valid_change E i d)
  obtain ⟨cap,passed,greatest⟩ := best_spec B ((test 0).mpr (zero _ _ _)) h
  obtain ⟨le,allows⟩ := E.limit_ok i (E.fill i.val)
  have eq := le_antisymm (Evidence.le_limit ((test _).mp passed) cap)
    (greatest _ le ((test _).mpr allows))
  exact congrArg (change (E.fill i.val) i) eq

def advanceFee (q h u : Nat) := 1 + h * (u + (q+5) + 4) + (q+5)

theorem advance_steps (small : ∀ M, (F M).steps ≤ u) (M : Profile m q) (i : Slot q) (h : Nat) :
    (advance F M i h).steps ≤ advanceFee q h u := by
  have le (d : Nat) : (trial F M i d).steps ≤ u + (q+5) :=
    Nat.add_le_add_right (small _) _
  exact Nat.add_le_add_right (best_steps le h) _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Grow

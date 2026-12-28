module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRoutePool

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Assignment

open RunBook.Repair (charge units wrong expense fits)
open Online.Adaptive (Policy Reader)

variable {R L k w : Nat} {b : User m} {α : Type}

variable (p : Pattern m n R) (E : Finset (User m))

def side (b : User m) : Finset (Fin n) :=
  if b ∈ E then (p.1 b)ᶜ else p.1 b

theorem exact_set {x : Route m n} :
    missed p x = E ↔ x ∈ Fintype.piFinset (side p E) := by
  rw [Finset.ext_iff,Fintype.mem_piFinset]
  refine forall_congr' fun b ↦ ?_
  rw [missed_iff,side]
  by_cases mem : b ∈ E <;> simp [mem]

def paid (E : Finset (User m)) := (∑ b ∈ E, (p.2 b).val) ≤ R

instance : Decidable (paid p E) := by unfold paid; infer_instance

def volume :=
  ∑ E : Finset (User m), if paid p E then
    ∏ b, (if b ∈ E then n - (p.1 b).card else (p.1 b).card) else 0

def draws := univ.filter (valid p)

theorem slice_eq :
    (draws p).filter (fun x ↦ missed p x = E) =
      if paid p E then Fintype.piFinset (side p E) else ∅ := by
  ext x
  rw [mem_filter,draws,mem_filter,and_iff_right (mem_univ _)]
  split
  · rename_i ok
    rw [← exact_set]
    exact and_iff_right_of_imp fun same ↦ by rwa [valid,same]
  rename_i no
  rw [iff_false_intro (notMem_empty x),iff_false]
  exact fun ⟨yes,same⟩ ↦ no (by rwa [paid,← same])

theorem uniform_count :
    (draws p).card = volume p := by
  rw [card_eq_sum_card_fiberwise (f := missed p) (t := univ)
    (fun _ _ ↦ mem_univ _),volume]
  refine sum_congr rfl fun E _ ↦ ?_
  rw [slice_eq p E]
  split
  · rw [Fintype.card_piFinset]
    refine prod_congr rfl fun b _ ↦ ?_
    unfold side
    split
    · rw [card_compl,Fintype.card_fin]
    rfl
  exact card_empty

theorem uniform_iff (pos : 0 < n) :
    (Pool.uniform m n pos).Dense L p ↔ n^(m+1) ≤ L * volume p := by
  change Fintype.card (Route m n) ≤ L * (draws p).card ↔ _
  rw [uniform_count p]
  simp only [Route,User,Fintype.card_fun,Fintype.card_fin]

end Assignment

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

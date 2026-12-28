module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRouteVolume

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

variable {p : Pattern m n R} {x : Route m n}

def forced (p : Pattern m n R) := univ.filter fun b ↦ p.1 b = ∅

theorem mem_forced : b ∈ forced p ↔ p.1 b = ∅ := by simp [forced]

def options (p : Pattern m n R) (b : User m) :=
  if b ∈ forced p then univ else p.1 b

theorem options_ne (pos : 0 < n) (p : Pattern m n R) (b : User m) :
    (options p b).Nonempty := by
  unfold options
  split
  · exact ⟨⟨0,pos⟩,mem_univ _⟩
  rename_i no
  exact ne_empty_iff_nonempty.mp (mt mem_forced.mpr no)

theorem forced_subset (p : Pattern m n R) (x : Route m n) : forced p ⊆ missed p x := by
  intro b mem
  rw [missed_iff,mem_forced.mp mem]
  exact notMem_empty _

theorem forced_cost (yes : valid p x) : paid p (forced p) :=
  (sum_le_sum_of_subset_of_nonneg (f := fun b ↦ (p.2 b).val) (forced_subset p x)
    (fun _ _ _ ↦ Nat.zero_le _)).trans yes

theorem optimal_iff :
    missed p x = forced p ↔ x ∈ Fintype.piFinset (options p) := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro eq b
    unfold options
    split
    · exact mem_univ _
    rename_i out
    rw [← eq,missed_iff,not_not] at out
    exact out
  intro all
  refine Subset.antisymm (fun b bad ↦ by_contra fun no ↦ missed_iff.mp bad ?_)
    (forced_subset p x)
  simpa only [options,ite_eq_right no] using all b

def product (p : Pattern m n R) := ∏ b, (options p b).card

theorem lower (ok : paid p (forced p)) : product p ≤ volume p := by
  rw [← uniform_count,product,← Fintype.card_piFinset]
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,by rwa [valid,optimal_iff.mpr hx]⟩

theorem volume_pos (pos : 0 < n) : 0 < volume p ↔ paid p (forced p) := by
  constructor
  · rw [← uniform_count,card_pos]
    rintro ⟨x,yes⟩
    exact forced_cost (mem_filter.mp yes).2
  intro ok
  apply lt_of_lt_of_le _ (lower ok)
  exact prod_pos fun b _ ↦ card_pos.mpr (options_ne pos p b)

theorem density_of_product (pos : 0 < n) (ok : paid p (forced p))
    (many : n^(m+1) ≤ L * product p) : (Pool.uniform m n pos).Dense L p :=
  (uniform_iff p pos).mpr (many.trans (Nat.mul_le_mul_left _ (lower ok)))

end Assignment

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

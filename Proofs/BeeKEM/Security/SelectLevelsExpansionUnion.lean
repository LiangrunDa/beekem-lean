module

public import Proofs.BeeKEM.Security.SelectLevelsExpansionVariation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

open Finset

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
local notation "μ" => law (draws S m q h) (uniform n)
local notation "D" => generate m q h hh K e
local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))
local notation "prob" => publicRate hh K e f k A S

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (p : Nat → Transcript (User m) → Prop)
    (uniq : ∀ {a b t}, p a t → p b t → a = b)
include uniq

theorem combine (s : Finset Nat) (b : Bool) :
    prob (fun t ↦ ∃ a ∈ s, p a t) b = ∑ a ∈ s, prob (p a) b := by
  let U := fun a ↦ Endpoint.actual D f B k (fun _ ↦ p a) b
  have disjoint : Set.PairwiseDisjoint (↑s) U := by
    intro a _ j _ ne
    exact Set.disjoint_left.mpr (fun _ l r ↦ ne (uniq l r))
  have eq : Endpoint.actual D f B k (fun _ t ↦ ∃ a ∈ s, p a t) b = ⋃ a ∈ s, U a := by
    ext v
    simp only [Endpoint.actual,Set.mem_ofPred_eq,U,Set.mem_iUnion,exists_prop]
  unfold publicRate originalRate
  rw [eq]
  exact measureReal_biUnion_finset disjoint fun _ _ ↦ Endpoint.measurable D f B k _ b

theorem combine_diff (s : Finset Nat) :
    diff (prob (fun t ↦ ∃ a ∈ s, p a t)) = ∑ a ∈ s, diff (prob (p a)) := by
  simp only [diff,combine hh K e f k A S p uniq,sum_sub_distrib]

theorem combine_le {s : Finset Nat} {N : Nat} (le : s ⊆ range N) :
    ENNReal.ofReal |diff (prob (fun t ↦ ∃ a ∈ s, p a t))| ≤
      ∑ a ∈ range N, ENNReal.ofReal |diff (prob (p a))| := by
  rw [combine_diff hh K e f k A S p uniq s]
  refine (ENNReal.ofReal_le_ofReal (abs_sum_le_sum_abs _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  exact sum_le_sum_of_subset_of_nonneg le (fun _ _ _ ↦ bot_le)

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

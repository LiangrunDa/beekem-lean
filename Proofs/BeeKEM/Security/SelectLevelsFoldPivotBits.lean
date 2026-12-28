module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPivotLibrary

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

namespace Personal

open LayerCuts (cut cuts mem_cuts)
variable {s H U V : Finset (User m)} {B C : Table m q} {w : Nat}

theorem fee_bound {Y : Finset (User m)} (free : Disjoint U V)
    (left : U ⊆ Y) (right : V ⊆ Y) :
    Separator.fee U V ≤ 2^Y.card := by
  refine (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [← card_union_of_disjoint free]
  exact card_le_card (union_subset left right)

def bits (s : Finset (User m)) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  let n := (active k i t \ s).card
  n + n + ∑ x ∈ mixed s k i t,
    (Nat.clog 2 ((reads k i t x).card+2) + Nat.clog 2 ((reads k i t x).card+1))

theorem price_le (s : Finset (User m)) (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    price s k i t ≤ 2^bits s k i t := by
  let V := active k i t \ s
  let M := mixed s k i t
  have inside : M ⊆ V := sdiff_subset_sdiff (inter_subset_left.trans subset_union_left) (Subset.refl _)
  have rest : other s M k i t ⊆ V := sdiff_subset_sdiff (Subset.refl _) subset_union_left
  have l : payers k i t \ (s ∪ M) ⊆ V := sdiff_subset_sdiff subset_union_left subset_union_left
  have r : keepers i t \ (s ∪ M) ⊆ V := sdiff_subset_sdiff subset_union_right subset_union_left
  simp only [price,bits,pow_add,← Finset.prod_pow_eq_pow_sum]
  refine Nat.mul_le_mul (Nat.mul_le_mul (fee_bound free inside rest)
    (fee_bound partition l r)) ?_
  refine prod_le_prod (fun _ _ ↦ ?_)
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

theorem bit_lower {z a : Nat} (pos : 0 < z) (high : z^a < price s k i t) :
    Nat.log 2 z * a < bits s k i t := by
  have low := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 pos.ne') a
  rw [← pow_mul] at low
  by_contra! few
  exact high.not_ge ((price_le s k i t).trans ((Nat.pow_le_pow_right (by decide) few).trans low))

end Personal

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

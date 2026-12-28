module

public import Proofs.BeeKEM.Security.SelectLevelsSharedConflict

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset TracePlan
open Names (Region Real)
open Neighborhood (Coord value)
open Exposure (revealed)
open Replay.Mixed (Seed encode)

variable {i j : Slot q} {hh : 0 < h} {k l : Nat} {p s : Region m}
    {t r : Transcript (User m)} {M N : Profile m q} {x : Coord m q}

open Concentration

variable {I : Type} {μ : Weights (Transcript (User m))}
    {f : Transcript (User m) → I} {U : Transcript (User m) → Prop} {u δ : ℝ≥0∞}

variable {R : Transcript (User m) → Transcript (User m) → Prop}
    (bound : Couple.Bound μ R u) (tiny : u < δ^2)
    (sub : ∀ t, U t → ∀ r, U r → Conflict hh i t k r → R t r)

def width (m q : Nat) := (q+1) * 2 + ((m+1) + (q+1))

include bound tiny sub

theorem rows :
    ∃ H : Sheet m q, μ.value (fun t ↦ U t ∧ ¬Meets hh i t H) ≤ (q+1 : ℝ≥0∞) * (δ + δ) := by
  let act (j : Slot q) (t : Transcript (User m)) := U t ∧ j < i ∧ IsUpdate t.log (j.val+1)
  let a (j : Slot q) (t : Transcript (User m)) := Cone.stamp (j.val+1) t
  let b (j : Slot q) (t : Transcript (User m)) := heightAt hh i t j
  choose H use using fun j : Slot q ↦ Couple.columns (p := act j) (a j) (b j) bound tiny
    (fun t ht r hr one two ↦ sub t ht.1 r hr.1 (.inr ⟨j,ht.2.1,ht.2.2,hr.2.2,one,two⟩))
  let bad (j : Slot q) (t : Transcript (User m)) := act j t ∧ ¬Couple.matchOne (a j) (b j) (H j) t
  have few := Couple.many μ bad use
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at few
  refine ⟨H,(μ.mono ?_).trans few⟩
  rintro t ⟨ht,no⟩
  by_contra! all
  refine no fun j lt hit ↦ ?_
  have yes : Couple.matchOne (a j) (b j) (H j) t := by
    by_contra diff
    exact all j ⟨⟨ht,lt,hit⟩,diff⟩
  cases eq : H j <;> rw [eq] at yes <;> exact yes

theorem within :
    ∃ D : Template m q, μ.value (fun t ↦ U t ∧ ¬Accepts hh k i t D) ≤ width m q * δ := by
  obtain ⟨H,one⟩ := rows bound tiny sub
  obtain ⟨M,two⟩ := Couple.mask (p := U) (demand hh i) (revealed q k) bound tiny
    (fun t ht r hr _ ha hb ↦ sub t ht r hr (.inl fun ok ↦ disjoint_left.mp ok ha hb))
  have both := add_le_add one two
  have cost : (q+1 : ℝ≥0∞) * (δ + δ) + Fintype.card (Coord m q) * δ = width m q * δ := by
    simp only [Coord,User,Slot,Fintype.card_sum,Fintype.card_fin,width,Nat.cast_add,Nat.cast_one,
      Nat.cast_mul,Nat.cast_ofNat]
    ring
  refine ⟨(H,M),(μ.mono ?_).trans ((μ.union_le _ _).trans (both.trans_eq cost))⟩
  rintro t ⟨ht,no⟩
  by_cases yes : Meets hh i t H
  · exact .inr ⟨ht,fun fit ↦ no ⟨yes,fit⟩⟩
  exact .inl ⟨ht,yes⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows

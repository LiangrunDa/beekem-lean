module

public import Proofs.BeeKEMVariants.D1.Embedding.Couple

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Embedding
open Finset Replay Controller Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle.OneKey.Meter ScalarTransfer UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

open Vault Replay.TaskBound
variable {B Q : ℕ} {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
variable {A Ω : Type} [Fintype Ω]
  (D : Ω → Actor B (P z).PK (P z).SK (Bits (bits z)) A)
  (slots : Fin Q ↪ Fin B) (R : ℕ)

def delta : ℝ := 𝔼 w, (rowMean S z (D w) B - rowMean S z (D w) 0)

def offset (a : Fin B) (side : Bool) := if side then a.val + 1 else a.val

structure Eligible : Prop where
  cover : ∀ w i, (D w).role i = .session → ∃ j, slots j = i
  score : ∀ w j s, Qualified S z (D w) (slots j) (offset (slots j) s)

omit [Fintype Ω] in
theorem no_session (w : Ω) (b : Fin B) (absent : (D w).role b ≠ .session) :
    rowMean S z (D w) (b.val+1) - rowMean S z (D w) b.val = 0 := by
  have zero (I : Coins B (Bits (bits z))) (d : Lane B (P z).PK (P z).SK (Bits (bits z)))
      (t : ℕ) : Vault.line (primitive S z) (D w) b I d t = 0 := by
    unfold Vault.line
    split
    · rename_i h
      exact (absent (issue_of_used _ _ _ _ _ ((flag_iff ..).mp h)).1).elim
    rfl
  unfold rowMean
  simp only [← expect_sub_distrib,Vault.row,zero,sub_self,Fintype.expect_const]

def part (j : Fin Q) (s : Bool) (w : Ω) :=
  sideGap S z (D w) (slots j) R (offset (slots j) s)

theorem total (pos : 0 < R) (elig : Eligible S z D slots) :
    delta S z D = ∑ j, ((𝔼 w, part S z D slots R j true w) -
                       (𝔼 w, part S z D slots R j false w)) := by
  simp_rw [← expect_sub_distrib]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun w _ ↦ ?_
  let f := rowMean S z (D w)
  let a := fun i : Fin B ↦ f (i.val+1) - f i.val
  have all : ∑ i, a i = f B - f 0 :=
    (Fin.sum_univ_eq_sum_range (fun j ↦ f (j+1) - f j) B).trans (sum_range_sub f B)
  refine all.symm.trans ?_
  have close : ∑ i, a i = ∑ j, a (slots j) := by
    rw [← sum_map]
    symm
    apply sum_subset (subset_univ _)
    intro b _ miss
    apply no_session S z D w b
    intro h
    obtain ⟨j,hj⟩ := elig.cover w b h
    exact miss (mem_map.mpr ⟨j,mem_univ _,hj⟩)
  rw [close]
  exact sum_congr rfl fun j _ ↦ row_difference S z (D w) (slots j) R pos
    (elig.score w j true) (elig.score w j false)

end BeeKEMVariants.Dynamic.Embedding
end

module

public import Proofs.BeeKEMVariants.D1.Machine.TapeOrder

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Tape

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT D1Wire D1Wire.Entropy

variable {d : Finset ℕ} {live : Bool} {n b : ℕ}

theorem triple_row {i : ℕ} (hi : i ∈ d) (live : Bool) (n b : ℕ) (u : ℕ → Bool) :
    (triple u (first d live n i) n i).value = rowOf (coins d live n b u) i := by
  have k := funext (key_at hi live n b u)
  have l := funext (left_at hi live n b u)
  have r := funext (right_at hi live n b u)
  simp only [triple,pull_value,pull_stop,rowOf,k,l,r]

theorem scan_map (n a : ℕ) (u : ℕ → Bool) (f : ℕ → Row) (is : List ℕ) (ok : is.Nodup)
    (hit : ∀ i ∈ is, (triple u (a+3*is.idxOf i*n) n i).value = f i) :
    (scan u n a is).value = is.map f := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih =>
    have head := hit i (List.mem_cons_self ..)
    simp only [List.idxOf_cons_self,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at head
    simp only [scan,head,triple_stop,List.map_cons]
    rw [ih _ (List.nodup_cons.mp ok).2]
    intro j hj
    have e := hit j (List.mem_cons_of_mem i hj)
    have ne : i ≠ j := by
      rintro rfl
      exact (List.nodup_cons.mp ok).1 hj
    rw [List.idxOf_cons_ne is ne,
      show a+3*(is.idxOf j).succ*n = a+3*n+3*is.idxOf j*n by rw [Nat.succ_eq_add_one]; ring] at e
    exact e

theorem scan_rows (d : Finset ℕ) (live : Bool) (n b : ℕ) (u : ℕ → Bool) :
    (scan u n (live.toNat*n) (d.sort (· ≤ ·))).value =
      (d.sort (· ≤ ·)).map (rowOf (coins d live n b u)) := by
  apply scan_map _ _ _ _ _ (d.sort_nodup _)
  intro i hi
  exact triple_row ((Finset.mem_sort _).mp hi) live n b u

theorem split_sorted (d : Finset ℕ) (live : Bool) (n b : ℕ) (u : ℕ → Bool) :
    (split n b live (d.sort (· ≤ ·)) u).value =
      describe live (d.sort (· ≤ ·)) (coins d live n b u) := by
  simp only [split,readAt,optional_stop,scan_stop,Nat.zero_add,scan_rows d live n b u,
    Finset.length_sort,describe]
  cases live
  · rfl
  simp [optional,pull_value,funext (own_at d n b u),funext (last_at d n b u),
    funext (word_at d n b u)]

theorem split_eq {is : List ℕ} (order : is = d.sort (· ≤ ·))
    (live : Bool) (n b : ℕ) (u : ℕ → Bool) :
    (split n b live is u).value = describe live is (coins d live n b u) := by
  rw [order,split_sorted]

end BeeKEMVariants.Dynamic.D1Tape

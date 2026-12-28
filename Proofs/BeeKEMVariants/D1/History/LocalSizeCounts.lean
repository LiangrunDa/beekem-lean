module

public import Proofs.BeeKEMVariants.D1.History.LocalReadyExchange

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalSize

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady

variable {U : Type} [DecidableEq U] {w r n k c b M Q : ℕ} {a x : U}
    {p : Population U w r} {s : Ledger.State U} {X Y : Input r w}
    {qs : List (Request U)} {A α β γ : Type}

def users (w r : ℕ) := 1+w+2*r

def posts (w r : ℕ) := 1+4*w+7*r

def fixedCost (w r : ℕ) := 2+6*w+14*r

def rounds (w r : ℕ) := fixedCost w r + 2*w*r

def total (X : Input r w) := ((List.finRange r).map fun i ↦ (X i).card).sum

theorem inhabitants (w r : ℕ) :
    Fintype.card (Fin (users w r)) = 1+w+2*r := Fintype.card_fin _

theorem represented (z : Fin (users w r)) :
    let p := people w r
    z = p.root ∨ (∃ j, z = p.former j) ∨ (∃ i, z = p.a i) ∨ ∃ i, z = p.b i := by
  have lt : z.val < 1+w+2*r := z.isLt
  by_cases zero : z.val = 0
  · exact .inl (Fin.ext zero)
  by_cases old : z.val < 1+w
  · exact .inr (.inl ⟨⟨z.val-1,by omega⟩,Fin.ext
      (show z.val = 1 + (z.val-1) by omega)⟩)
  by_cases left : z.val < 1+w+r
  · exact .inr (.inr (.inl ⟨⟨z.val-(1+w),by omega⟩,Fin.ext
      (show z.val = 1+w+(z.val-(1+w)) by omega)⟩))
  exact .inr (.inr (.inr ⟨⟨z.val-(1+w+r),by omega⟩,Fin.ext
    (show z.val = 1+w+r+(z.val-(1+w+r)) by omega)⟩))

theorem total_le (X : Input r w) : total X ≤ w*r := by
  have bound (rows : List (Fin r)) :
      (rows.map fun i ↦ (X i).card).sum ≤ w*rows.length := by
    induction rows with
    | nil => exact Nat.le_refl _
    | cons i rows ih =>
      have h : (X i).card ≤ w := (Finset.card_le_univ _).trans_eq (Fintype.card_fin w)
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  simpa [total] using bound (List.finRange r)

theorem total_eq (X : Input r w) (size : ∀ i, (X i).card = k) : total X = k*r := by
  have eq (rows : List (Fin r)) : (rows.map fun i ↦ (X i).card).sum = k*rows.length := by
    induction rows with
    | nil => rfl
    | cons i rows ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,ih,size,Nat.mul_succ,Nat.add_comm]
  simpa [total] using eq (List.finRange r)

variable (d : Schedule p)

theorem length (X Y : Input r w) :
    (d.requests X Y).length = fixedCost w r + total X + total Y := by
  rw [d.size,fixedCost,Nat.add_assoc (2+6*w+14*r),total,total]
  congr 1
  induction List.finRange r with
  | nil => rfl
  | cons i rows ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem diagonal (X : Input r w) :
    (d.requests X X).length = fixedCost w r + 2*total X := by
  rw [length]; omega

theorem fixed_weight (X : Input r w) (size : ∀ i, (X i).card = k) :
    (d.requests X X).length = fixedCost w r + 2*k*r := by
  rw [diagonal,total_eq _ size,Nat.mul_assoc]

theorem uniform (X Y : Input r w) : (d.requests X Y).length ≤ rounds w r := by
  rw [length,rounds,Nat.mul_assoc]
  have := total_le X
  have := total_le Y
  omega

theorem full : (d.requests (fun _ ↦ Finset.univ) (fun _ ↦ Finset.univ)).length = rounds w r :=
  fixed_weight d _ (k := w) (fun _ ↦ Fintype.card_fin _)

theorem prefix_counts (pre : qs.IsPrefix (d.requests X Y)) :
    let t := execute p qs
    t.log.length = qs.length ∧ qs.length ≤ rounds w r ∧
      t.hist.seen.card ≤ posts w r ∧ t.hist.rank ≤ posts w r + 1 ∧
      ∀ x, (t.hist.inbox x).card ≤ posts w r := by
  have length : qs.length ≤ rounds w r := pre.length_le.trans (uniform d X Y)
  have le : (execute p qs).hist.Extends (execute p (d.requests X Y)).hist := by
    obtain ⟨rest,eq⟩ := pre
    rw [← eq,execute,execute,Ledger.run_append]
    exact Ledger.run_extends _ _
  have bound : (execute p qs).hist.seen.card ≤ posts w r :=
    (Finset.card_le_card le.seen).trans_eq (d.count_seen X Y)
  refine ⟨?_,length,bound,?_,fun x ↦ (Finset.card_le_card ((execute p qs).hist.sub x)).trans bound⟩
  · rw [execute,Ledger.run_length,show (Ledger.init p.root).log.length = 0 from rfl,Nat.zero_add]
  rw [execute,(Ledger.valid_run (Ledger.valid_init _) _).reachable.rank_eq]
  exact Nat.succ_le_succ bound

end BeeKEMVariants.Dynamic.D1LocalSize

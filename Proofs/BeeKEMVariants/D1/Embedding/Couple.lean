module

public import Proofs.BeeKEMVariants.D1.Embedding.Combine
public import Proofs.BeeKEMVariants.D1.Vault.Swap

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Embedding
open Finset Replay Controller Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret (Bits)
open Oracle.OneKey.Meter ScalarTransfer UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

open Controller.RootGate Vault

variable {κ W : Type} {B : ℕ}

def switch (q : Fin B) (v : Coins B W × Bank B κ W) : Coins B W × Bank B κ W :=
  (Function.update v.1 q (v.2 q).2.1,
   Function.update v.2 q ((v.2 q).1,v.1 q,(v.2 q).2.2))

def trade (q : Fin B) : Equiv.Perm (Coins B W × Bank B κ W) :=
  Function.Involutive.toPerm (switch q) (by
    intro v
    simp [switch,Function.update_idem])

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
variable {A : Type} (M : Vault.Actor B (P z).PK (P z).SK (Bits (bits z)) A)
    (q : Fin B) (R : ℕ)

theorem word_trade (v : Coins B (Bits (bits z)) × Draws S z B) :
    atRule (target M q) (generate S z) 2 (trade q v).2 =
      rewriteWord q v.1 (atRule (target M q) (generate S z) 2 v.2) := by
  change atRule _ _ _ (switch q v).2 = _
  funext i
  by_cases h : i = q
  · subst i
    simp [switch,atRule,target,rewriteWord,generate]
  simp [switch,atRule,rewriteWord,h]

def costSide (t : ℕ) : ℝ :=
  𝔼 I : Coins B (Bits (bits z)), paid
    (read (generate S z) (choose (primitive S z) (driver M t I) (target M q)))
    (pay (generate S z) (score (primitive S z) (driver M t I) (target M q))) R 2

theorem equal_cost (hR : 0 < R) :
    costSide S z M q R (q.val+1) = costSide S z M q R q.val := by
  apply paid_outer (primitive S z) (target M q) (generate S z) 2
    (target M q) (generate S z) hR (driver M (q.val+1)) (driver M q.val) (trade q)
  intro v
  rw [word_trade]
  exact joint_shift _ _ _ _ _ (by simp [atRule,target])

def sideGap (t : ℕ) : ℝ :=
  𝔼 I : Coins B (Bits (bits z)), gap
    (read (generate S z) (choose (primitive S z) (driver M t I) (target M q)))
    (pay (generate S z) (score (primitive S z) (driver M t I) (target M q))) R

def rowMean (t : ℕ) : ℝ :=
  𝔼 I : Coins B (Bits (bits z)), 𝔼 x : Draws S z B,
    verdict M t I (primitive S z) (plain (draw S z x))

def Qualified (t : ℕ) : Prop :=
  ∀ I (x : Draws S z B), Safe (primitive S z) M q t I (plain (draw S z x))

theorem actual_line (pos : 0 < R) (t : ℕ) (ok : Qualified S z M q t) :
    (𝔼 I : Coins B (Bits (bits z)), 𝔼 x : Draws S z B,
      Vault.line (primitive S z) M q I (plain (draw S z x)) t) =
    sideGap S z M q R t + costSide S z M q R t := by
  rw [sideGap,costSide,← expect_add_distrib]
  refine expect_congr rfl fun I _ ↦ ?_
  rw [gap,sub_add_cancel,← paid_zero _ _ _ _ pos,paid_joint _ _ _ _ _ pos]
  refine expect_congr rfl fun x _ ↦ ?_
  rw [honest _ _ _ _ _ _ (ok I x),atRule_zero]
  rfl

theorem row_difference (pos : 0 < R) (l : Qualified S z M q (q.val+1))
    (r : Qualified S z M q q.val) :
    rowMean S z M (q.val+1) - rowMean S z M q.val =
      sideGap S z M q R (q.val+1) - sideGap S z M q R q.val := by
  rw [rowMean,rowMean,← expect_sub_distrib]
  simp_rw [← expect_sub_distrib,Vault.row]
  simp only [expect_sub_distrib]
  rw [actual_line S z M q R pos _ l, actual_line S z M q R pos _ r,
      equal_cost S z M q R pos]
  ring

end BeeKEMVariants.Dynamic.Embedding
end

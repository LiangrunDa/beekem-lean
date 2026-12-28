module

public import Proofs.BeeKEM.Security.FrontierRelayPrice
public import Proofs.BeeKEM.Security.FrontierReadCost
public import Proofs.BeeKEM.Security.FrontierTouchCost
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset Online TracePlan Accounting

variable {m q h k d : Nat} {p : 0 < h} {i : Slot q} {t : Transcript (User m)}

private theorem choose_fib (a b : Nat) : (a+b).choose a ≤ Nat.fib (a+b+min a b+1) := by
  have aux (n j : Nat) : n.choose j ≤ Nat.fib (n+j+1) := by
    rw [Nat.fib_succ_eq_sum_choose]
    exact single_le_sum (f := fun u : Nat × Nat ↦ u.1.choose u.2)
      (fun _ _ ↦ Nat.zero_le _) (show (n,j) ∈ antidiagonal (n+j) from mem_antidiagonal.mpr rfl)
  rcases le_total a b with le|le
  · rw [min_eq_left le]
    exact aux _ _
  rw [min_eq_right le,Nat.choose_symm_add]
  exact aux _ _

theorem price_fib :
    Cuts.price p k i t ≤ Nat.fib (Cuts.total p k i t + Cuts.edits p k i t + 1) := by
  rw [Cuts.price,Cuts.firstCost,Cuts.rowCost,Separator.fee,Separator.fee]
  refine (Nat.mul_le_mul (choose_fib _ _) (choose_fib _ _)).trans ?_
  rw [Cuts.total,Cuts.edits,add_add_add_comm]
  conv_rhs => rw [Nat.fib_add]
  exact Nat.le_add_left _ _

variable (run : Replay.RealLog q p k t) (hit : Screen.Accept k i.val t)
include run hit

theorem edits_read : Cuts.edits p k i t + 1 ≤ t.log.countP readOnly := by
  have first := blocked_reads hit
  have second := old_traffic run hit.2.2
  unfold Cuts.edits
  omega

theorem price_read (full : Cuts.Full p k i t) (few : t.log.countP readOnly ≤ d+1) :
    Cuts.price p k i t ≤ (q+1)^d := by
  apply (Cuts.edits_bound run hit full).trans
  apply Nat.pow_le_pow_right (Nat.succ_pos _)
  have bound := edits_read run hit
  omega

theorem total_delivery (full : Cuts.Full p k i t) :
    Cuts.total p k i t + t.log.countP delivery + 1 ≤ q := by
  have first := Cuts.total_le run hit full
  have second := touched_delivery run hit
  omega

theorem price_delivery (full : Cuts.Full p k i t) :
    Cuts.price p k i t ≤ 2^(q - (t.log.countP delivery + 1)) := by
  apply Cuts.price_total.trans
  apply Nat.pow_le_pow_right (by decide)
  have bound := total_delivery run hit full
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

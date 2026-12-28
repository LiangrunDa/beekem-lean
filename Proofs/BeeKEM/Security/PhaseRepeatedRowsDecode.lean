module

public import Proofs.BeeKEM.Security.PhaseRepeatedRowsSeries
public import Proofs.BeeKEM.Security.PhaseRepeatedPaths

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Rows

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m d : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {s : View} {rs : List Nat}

variable {l start op : Nat} {ls : List Nat}

theorem elapsed_le (ok : ∀ z ∈ rs, z ≤ r+1) : elapsed rs ≤ rs.length * (r+2) := by
  induction rs with
  | nil => simp [elapsed]
  | cons z zs ih =>
    rw [elapsed,List.length_cons,Nat.succ_mul]
    obtain ⟨top,rest⟩ := List.forall_mem_cons.mp ok
    have := ih rest
    omega

theorem funded (limit : Cycles.budget l (chain r d) ≤ q+1) (v : Nat → Bool) :
    l + 6 + elapsed (schedule r d v) ≤ q+2 := by
  rw [chain_budget] at limit
  have cap : elapsed (schedule r d v) ≤ d*(r+2) := by
    have size : (schedule r d v).length = d := by simp [schedule]
    refine le_trans (elapsed_le (r := r) ?_) (by rw [size])
    simp only [schedule,List.forall_mem_ofFn_iff]
    intro i
    split <;> omega
  have more := Nat.mul_le_mul_left d (show r+2 ≤ r+4 by omega)
  unfold prefixCost at limit
  omega

theorem restored_self (start r : Nat) (rs : List Nat) :
    RestoredAt start (r :: rs) (start+r) :=
  restored_cons.mpr (.inl rfl)

theorem restored_min (ok : RestoredAt start (r :: rs) op) : start+r ≤ op := by
  rcases restored_cons.mp ok with rfl | tail
  · exact le_rfl
  exact (Nat.le_succ _).trans (before_restore tail)

theorem restored_nil (op start : Nat) : ¬ RestoredAt start [] op := by
  simp [RestoredAt,markers]

theorem decode (a : start + elapsed rs ≤ q+2) (b : start + elapsed ls ≤ q+2)
    (same : ∀ op, start ≤ op → op ≤ q+1 → (RestoredAt start rs op ↔ RestoredAt start ls op)) :
    rs = ls := by
  induction rs generalizing start ls with
  | nil =>
    cases ls with
    | nil => rfl
    | cons y ys =>
      rw [elapsed] at b
      exact False.elim (restored_nil _ _
        ((same _ (Nat.le_add_right _ y) (by omega)).mpr (restored_self _ _ _)))
  | cons z zs ih =>
    rw [elapsed] at a
    have found := (same _ (Nat.le_add_right _ z) (by omega)).mp (restored_self _ _ _)
    cases ls with
    | nil => exact False.elim (restored_nil _ _ found)
    | cons y ys =>
      rw [elapsed] at b
      have back := (same _ (Nat.le_add_right _ y) (by omega)).mpr (restored_self _ _ _)
      have small := restored_min found
      have large := restored_min back
      have eq : z = y := by omega
      subst y
      apply congrArg (z :: ·)
      apply ih (start := start+z+1) (by omega) (by omega)
      intro op lo hi
      have now := same op (by omega) hi
      have past : op ≠ start+z := by omega
      simpa only [restored_cons,past,false_or] using now

def bit (l : Nat) (rs : List Nat) (i : Wide.Slot q) : Bool :=
  decide (i.val+1 ≤ l+5) ||
    (markers (l+6) rs).any fun z ↦ decide (i.val+1 = z.1 + z.2)

theorem bit_iff :
    bit l rs i = true ↔ i.val+1 ≤ l+5 ∨ RestoredAt (l+6) rs (i.val+1) := by
  simp only [bit,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Prod.exists,RestoredAt]

theorem bit_injective (a : l+6 + elapsed rs ≤ q+2) (b : l+6 + elapsed ls ≤ q+2)
    (eq : bit (q := q) l rs = bit l ls) : rs = ls := by
  apply decode a b
  intro op lo hi
  let j : Wide.Slot q := ⟨op-1,by omega⟩
  have val : j.val+1 = op := Nat.sub_add_cancel (by omega)
  have atOp := congrArg (· = true) (congrFun eq j)
  rw [propext bit_iff,propext bit_iff,val] at atOp
  simpa only [show ¬ op ≤ l+5 by omega,false_or] using Iff.of_eq atOp

end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase

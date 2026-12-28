module

public import Proofs.BeeKEM.Security.LotteryCostRetryWitness

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open Cost (Tick)
open MeasureTheory
open AddressSampler (finite finite_prod finite_preserving)

variable {w L : Nat}

def accumulate : List (Fin w) → Tick Nat
  | [] => ⟨0, 1⟩
  | x :: xs =>
    let r := accumulate xs
    ⟨x.val + w * r.value, r.steps + 5⟩

theorem accumulate_steps (xs : List (Fin w)) : (accumulate xs).steps = 5 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [accumulate, List.length_cons, ih, Nat.mul_succ]

theorem accumulate_value (x : Fin L → Fin w) :
    (accumulate (List.ofFn x)).value = (finFunctionFinEquiv x).val := by
  change _ = ∑ i, (x i).val * w ^ i.val
  induction L with
  | zero => simp [accumulate]
  | succ L ih =>
    rw [List.ofFn_succ, accumulate, Fin.sum_univ_succ]
    simp only [ih, Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ, pow_succ,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

def pack (x : Fin L → Fin w) : Tick (Fin (w^L)) :=
  if h : w = 1 then ⟨⟨0, by simp [h]⟩, 2⟩ else
    let xs := List.ofFn x
    let r := accumulate xs
    ⟨⟨r.value, by
       rw [show r.value = _ from accumulate_value x]
       exact (finFunctionFinEquiv x).isLt⟩, r.steps + 3 * xs.length + 1⟩

theorem pack_value (x : Fin L → Fin w) : (pack x).value = finFunctionFinEquiv x := by
  unfold pack
  split
  · rename_i hw
    subst w
    have cap := (finFunctionFinEquiv x).isLt
    simp only [one_pow] at cap
    exact Fin.ext ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ cap)).symm)
  · exact Fin.ext (accumulate_value x)

theorem pack_steps (x : Fin L → Fin w) :
    (pack x).steps ≤ 8 * Nat.clog 2 (w^L * L) + 2 := by
  unfold pack
  split
  · exact Nat.le_add_left _ _
  · rename_i ne
    dsimp only
    rw [accumulate_steps, List.length_ofFn]
    by_cases pos : 0 < L
    · have low := (x ⟨0,pos⟩).isLt
      have two : 2 ≤ w := by omega
      have le : 2^L ≤ w^L * L := by
        simpa only [mul_one] using Nat.mul_le_mul (Nat.pow_le_pow_left two L) (show 1 ≤ L from pos)
      have cap := Nat.clog_mono_right 2 le
      rw [Nat.clog_pow 2 L (by decide)] at cap
      omega
    · omega

theorem recover (x : Fin L → Fin w) : (Catalog.indices (pack x).value).value = x := by
  simp only [Catalog.indices, Cost.Path.table_value, pack_value, Equiv.symm_apply_apply]

noncomputable def independent (w L : Nat) : Measure (Fin L → Fin w) :=
  Measure.pi fun _ ↦ finite (Fin w)

theorem independent_eq : independent w L = finite (Fin L → Fin w) := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [independent, Measure.pi_singleton]
  simp [finite, ENNReal.inv_pow]

theorem pack_law : MeasurePreserving (fun x ↦ (pack x).value)
    (independent w L) (finite (Fin (w^L))) := by
  rw [independent_eq]
  simp_rw [pack_value]
  exact finite_preserving finFunctionFinEquiv

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

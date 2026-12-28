module

public import Proofs.BeeKEM.Security.LotteryClear

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M u a r w : Nat}

open Finset

def hits (p : Fin w → Bool) := univ.filter fun j ↦ p j

def Dense (a : Nat) (p : Fin w → Bool) : Prop := w ≤ a * (hits p).card

def misses (p : Fin w → Bool) := univ.filter fun j ↦ p j = false

def failed (p : Fin w → Bool) (L : Nat) : Finset (Fin (w^L)) :=
  univ.filter fun n ↦ ∀ j, p (finFunctionFinEquiv.symm n j) = false

variable {p : Fin w → Bool}

theorem split (p : Fin w → Bool) : (misses p).card + (hits p).card = w := by
  simp only [misses, hits, ← Bool.not_eq_true]
  rw [add_comm, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

theorem halve (pos : 0 < a) (good : Dense a p) : 2 * (misses p).card ^ a ≤ w ^ a := by
  unfold Dense at good
  have le := (split p).trans_le good
  conv_rhs => rw [← split p]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  refine le_trans ?_ (CoveringArray.power_step _ _ _)
  rw [two_mul]
  apply Nat.add_le_add_left
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans le)

theorem missed (p : Fin w → Bool) (L : Nat) : (failed p L).card ≤ (misses p).card ^ L := by
  let f : (failed p L) → (Fin L → (misses p)) := fun s j ↦
    ⟨_, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp s.property).2 j⟩⟩
  have inj : Function.Injective f := by
    intro s t eq
    apply Subtype.ext
    apply finFunctionFinEquiv.symm.injective
    exact funext fun i ↦ congrArg Subtype.val (congrFun eq i)
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

theorem count (pos : 0 < a) (good : Dense a p) (r : Nat) :
    2^r * (failed p (a*r)).card ≤ w^(a*r) := by
  have estimate := Nat.pow_le_pow_left (halve pos good) r
  rw [mul_pow, ← pow_mul, ← pow_mul] at estimate
  exact (Nat.mul_le_mul_left _ (missed p _)).trans estimate

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

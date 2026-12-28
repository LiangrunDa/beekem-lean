module

public import Proofs.BeeKEM.PPT.Frontier.CopyMix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Oracle.RandomBits (clipped clipped_pos clipped_le)

def cap (m q : Nat → Nat) : Nat → Nat := fun z ↦ (q z + 3) * seats (m z) (q z)

def pack (m q : Nat → Nat) (z k a : Nat) : Nat := k * seats (m z) (q z) + a

def unpack (m q : Nat → Nat) (u : Nat × Nat) : Nat × Nat :=
  let n := seats (m u.1) (q u.1)
  (u.2 / n, u.2 % n)

variable {m q : Nat → Nat}

theorem seats_poly (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ seats (m z) (q z)) :=
  (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))

theorem cap_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (cap m q) :=
  (pq.add (PolyBound.const 3)).mul (seats_poly pm pq)

theorem unpack_time (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary) :
    ComputableInPolyTime (unpack m q) (encProd encUnary encUnary) (encProd encUnary encUnary) := by
  have z : ComputableInPolyTime Prod.fst (encProd encUnary encUnary) encUnary := by fun_prop
  have u : ComputableInPolyTime Prod.snd (encProd encUnary encUnary) encUnary := by fun_prop
  have size := unary_add' (unary_add' (hm.comp z) (.const 1)) (unary_add' (hq.comp z) (.const 1))
  exact (unary_div' u size).prod (unary_mod' u size)

theorem unpack_pack (m q : Nat → Nat) (z k : Nat) (a : Fin (seats (m z) (q z))) :
    unpack m q (z,pack m q z k a.val) = (k,a.val) := by
  dsimp only [unpack, pack]
  rw [Nat.mul_add_mod_of_lt a.isLt, Nat.mul_comm k, Nat.mul_add_div (Nat.zero_lt_of_lt a.isLt),
    Nat.div_eq_of_lt a.isLt, Nat.add_zero]

theorem pack_bounds (m q : Nat → Nat) (z k : Nat) (lo : 1 ≤ k) (hi : k ≤ q z + 2)
    (a : Fin (seats (m z) (q z))) :
    1 ≤ pack m q z k a.val ∧ pack m q z k a.val ≤ cap m q z + 2 := by
  have pos := Nat.mul_pos lo (Nat.zero_lt_of_lt a.isLt)
  have up := Nat.mul_le_mul_right (seats (m z) (q z)) (Nat.succ_le_succ hi)
  rw [Nat.succ_mul] at up
  exact ⟨Nat.le_trans pos (Nat.le_add_right _ _),
    ((Nat.add_le_add le_rfl a.isLt.le).trans up).trans (Nat.le_add_right _ _)⟩

theorem sum_window (pm : PolyBound m) (pq : PolyBound q)
    (X : Nat → Nat → Nat → ℝ) {g : Nat → Nat → ℝ} (small : WindowSmall (cap m q) g)
    (step : ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ a : Fin (seats (m z) (q z)),
      |X z k a.val - X z k (a.val + 1)| ≤ g z (pack m q z k a.val)) :
    UniformSmall (Residual.magnitude (fun z k ↦
      X z (clipped q z k) 0 - X z (clipped q z k) (seats (m z) (q z)))) := by
  obtain ⟨ε, tiny, bound⟩ := small
  refine ⟨_, tiny.mul_poly (seats_poly pm pq), fun z k hk ↦ ?_⟩
  have lo := clipped_pos q z hk
  have hi := clipped_le q z k
  have close := Hybrid.telescope (X z (clipped q z k)) (seats (m z) (q z))
    (ε := ε z) (fun j hj ↦ by
      obtain ⟨low, high⟩ := pack_bounds m q z _ lo hi ⟨j,hj⟩
      exact (step z _ lo hi ⟨j,hj⟩).trans (bound z _ low high))
  simpa only [Residual.magnitude, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal close

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

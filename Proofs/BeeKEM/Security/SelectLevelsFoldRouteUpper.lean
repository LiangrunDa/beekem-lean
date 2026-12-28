module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRouteProduct
public import Proofs.BeeKEM.Security.SelectLevelsReserveTable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Assignment

open RunBook.Repair (charge units wrong expense fits)
open Online.Adaptive (Policy Reader)

variable {R L k w : Nat} {b : User m} {α : Type}

variable {p : Pattern m n R} {x : Route m n}

def positive (p : Pattern m n R) := ∀ b, 0 < (p.2 b).val

theorem errors_bound (pos : positive p) (ok : valid p x) : (missed p x).card ≤ R := by
  have le := sum_le_sum (s := missed p x) (fun b _ ↦ show 1 ≤ (p.2 b).val from pos b)
  exact le_trans (by simpa using le) ok

theorem table_bound {u : Nat} (p : Pattern m (u+2) R) (pos : positive p) :
    volume p ≤ product p * ((m+1)*(u+2))^R := by
  rw [← uniform_count]
  refine le_trans (card_le_card ?_) (Reserve.table_bound (options_ne (by omega) p) R)
  intro x hx
  apply Reserve.listed.mpr
  refine le_trans (card_le_card ?_) (errors_bound pos (mem_filter.mp hx).2)
  intro b mem
  rw [Reserve.outside_iff,options] at mem
  split at mem
  · exact (mem (mem_univ _)).elim
  exact missed_iff.mpr mem

theorem upper (hn : 0 < n) (pos : positive p) :
    volume p ≤ product p * ((m+1)*n)^R := by
  rcases n with _ | _ | n
  · exact (Nat.lt_irrefl _ hn).elim
  · have few : volume p ≤ 1 := by
      rw [← uniform_count]
      simpa [Route,Fintype.card_fun] using card_le_univ (draws p)
    have many : 0 < product p := prod_pos fun b _ ↦ card_pos.mpr (options_ne hn p b)
    exact few.trans (Nat.mul_pos many (pow_pos (Nat.mul_pos (Nat.succ_pos _) hn) R))
  exact table_bound p pos

theorem product_of_density (hn : 0 < n) (pos : positive p)
    (ok : (Pool.uniform m n hn).Dense L p) :
    paid p (forced p) ∧ n^(m+1) ≤ L * ((m+1)*n)^R * product p := by
  have le := (uniform_iff p hn).mp ok
  refine ⟨(volume_pos hn).mp ?_,?_⟩
  · exact Nat.pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos hn _) le)
  refine le.trans ((Nat.mul_le_mul_left L (upper hn pos)).trans ?_)
  exact le_of_eq (by ac_rfl)

end Assignment

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

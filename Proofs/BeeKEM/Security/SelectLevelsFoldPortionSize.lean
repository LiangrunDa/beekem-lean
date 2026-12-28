module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPortionHot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Portions

variable {X V : Type} {A B : Finset X} {D : Finset V} {x y : X} {v w : V}
    {ok : X → V → Prop} {c f : X → Option V} {e n m l : Nat}

variable {z a b : Nat}

theorem width (cap : A.card ≤ m * n) (pos : 0 < l) (c : X → Option V) [Fintype V] :
    (hot c A (n/l)).card ≤ m*l := by
  have lt := Nat.lt_mul_div_succ n pos
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (n/l))
  rw [mul_assoc]
  exact (hot_size _ _ _).trans (cap.trans (Nat.mul_le_mul_left _ lt.le))

theorem add_le {i j : Nat} (large : 2 ≤ z)
    (one : z^(a+1) * i ≤ n) (two : z^(a+1) * j ≤ n) :
    z^a * (i+j) ≤ n := by
  rw [pow_succ,mul_comm (z^a),mul_assoc] at one two
  rw [mul_add]
  have x := (Nat.mul_le_mul_right _ large).trans one
  have y := (Nat.mul_le_mul_right _ large).trans two
  omega

theorem rare_le (cheap : l ≤ z^b) (a n : Nat) :
    z^a * (l * (n / z^(a+b))) ≤ n := by
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cheap)).trans ?_
  rw [← pow_add]
  exact Nat.mul_div_le _ _

theorem accuracy {i j : Nat} (large : 2 ≤ z)
    (few : z^(a+1) * i ≤ n) (cheap : l ≤ z^b)
    (le : j ≤ i + l * (n / z^(a+1+b))) :
    z^a * j ≤ n :=
  (Nat.mul_le_mul_left _ le).trans (add_le large few (rare_le cheap _ _))

theorem Sparse.accuracy (sub : B ⊆ A) (sparse : Sparse ok B (n / z^(a+1+b)))
    (large : 2 ≤ z) (cheap : D.card ≤ z^b)
    (few : z^(a+1) * (missed ok A D).card ≤ n) :
    z^a * B.card ≤ n :=
  Portions.accuracy large few cheap (sparse.bound sub D)

theorem Good.use_tail [Fintype V] (h : Good ok A c)
    (large : 1 ≤ z) (cap : A.card ≤ m * n)
    (small : z^a * (tail c A (n/z^b)).card ≤ n) :
    ∃ D : Finset V, D.card ≤ m*z^b ∧ z^a * (missed ok A D).card ≤ n :=
  ⟨hot c A (n/z^b),width cap (pow_pos large _) c,
    (Nat.mul_le_mul_left _ (card_le_card (h.hot_cover _))).trans small⟩

end Portions

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

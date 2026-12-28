module

public import Proofs.BeeKEM.Security.VisibleRouteFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Prefix

open Agreement Phase.Private Phase.Private.Single

section

variable {P : Suite} {m n q j a d : Nat} {i : Target.Choice m q}

theorem index_lt {d q : Nat} (lt : d < q) (x : User m) : index d x < q * (m+1) := by
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right (m+1) lt)
  rw [index,Nat.succ_mul]
  exact Nat.add_lt_add_left x.isLt _

theorem index_inj {x y : User m} {b : Nat} (eq : index d x = index b y) : d = b ∧ x = y := by
  have ord {l r : Nat} {u v : User m} (lt : l < r) : index l u < index r v :=
    (index_lt lt u).trans_le (Nat.le_add_right _ _)
  have same : d = b := le_antisymm (le_of_not_gt fun lt ↦ (ord lt).ne eq.symm)
    (le_of_not_gt fun lt ↦ (ord lt).ne eq)
  subst b
  exact ⟨rfl,Fin.ext (Nat.add_left_cancel eq)⟩

theorem index_exists (a : Fin ((q+1) * (m+1))) :
    ∃ (i : Slot q) (x : User m), index i.val x = a.val := by
  refine ⟨⟨a.val / (m+1),(Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr a.isLt⟩,
    ⟨a.val % (m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩,?_⟩
  exact Nat.div_add_mod' _ _

theorem finish_route {s : Strategy (User m) (Response (User m) P n)} (ok : s.Within j)
    (room : d+j ≤ q) (g : Veil.Cache (User m) P) : route (q * (m+1)) d g s = s := by
  induction s generalizing d j g with
  | stop => rfl
  | ask r next ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      have lt : d < q := by omega
      have one : send (q * (m+1)) d g r = r := by
        cases r <;> simp [send,index_lt lt]
      have two (y : Response (User m) P n) : answer (q * (m+1)) d g r y = y := by
        cases r <;> simp [answer,index_lt lt]
      rw [route,one]
      congr 1
      funext y
      rw [two]
      exact ih y (ok y) (by omega) _

theorem finish {A : Player P n m} (ok : Game.QueryBound A q) :
    run (q * (m+1)) A = A :=
  funext fun y ↦ finish_route (ok y) (Nat.zero_add q).le _

theorem fixed {v : Target.ViewState (User m)}
    {s : Strategy (User m) (Response (User m) P n)} (ok : Target.Fixed i j v s)
    (g : Veil.Cache (User m) P) : Target.Fixed i j v (route a d g s) := by
  induction s generalizing d j v g with
  | stop => trivial
  | ask r next ih =>
    rw [Target.Fixed] at ok
    rw [route,Target.Fixed]
    have adv : Target.advance v (send a d g r) = Target.advance v r := by
      cases r with
      | compromise =>
        rw [send,VisibleRoute.send]
        split_ifs <;> rcases v with ⟨_|_,_⟩ <;> rfl
      | _ => rfl
    rw [adv]
    refine ⟨?_,fun _ ↦ ih _ (ok.2 _) _⟩
    cases r with
    | compromise =>
      rw [send,VisibleRoute.send]
      split_ifs <;> exact fun _ _ h ↦ nomatch h
    | _ => exact ok.1

theorem before (a : Nat) {A : Player P n m} (ok : Target.Before i A) :
    Target.Before i (run a A) :=
  fun y ↦ fixed (ok y) none

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Prefix

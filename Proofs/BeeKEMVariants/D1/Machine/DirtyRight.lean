module

public import Proofs.BeeKEMVariants.D1.Machine.Dirty

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Dirty

open D1Pool (Changes Delta row layout)
open HotRoster (Key)
open Std.DTreeMap.Internal

variable {M n a b c : ℕ}

variable {old l r : T M} {x y : Changes M}

def turnR (k : Key M) (l r : T M) (x y : Changes M) : Part M :=
  probe l fun l ↦ probe r fun r ↦
    match l,r with
    | .leaf,.leaf => fork 1 k nil nil
    | .leaf,.inner rs rk _ rl rr =>
      probe rl fun rl ↦ probe rr fun rr ↦
        match rl,rr with
        | .leaf,.leaf => fork 2 k nil (ref r y)
        | .leaf,.inner .. => fork 3 rk (fork 1 k nil nil) (ref rr (right y))
        | .inner _ rlk _ _ _,.leaf => fork 3 rlk (fork 1 k nil nil) (fork 1 rk nil nil)
        | .inner rls _ _ _ _,.inner .. =>
          fork (1+rs) rk (fork (1+rls) k nil (ref rl (left y))) (ref rr (right y))
    | .inner ls _ _ _ _,.leaf => fork (1+ls) k (ref l x) nil
    | .inner ls _ _ _ _,.inner rs rk _ rl rr =>
      if rs > delta*ls then
        probe rl fun rl ↦ probe rr fun rr ↦
          match rl, rr with
          | .inner rls rlk _ rll rlr, .inner rrs _ _ _ _ =>
            if rls < ratio*rrs then
              fork (1+ls+rs) rk (fork (1+ls+rls) k (ref l x) (ref rl (left y)))
                (ref rr (right y))
            else
              probe rll fun rll ↦ probe rlr fun rlr ↦
                fork (1+ls+rs) rlk
                  (fork (1+ls+rll.size) k (ref l x) (ref rll (left (left y))))
                  (fork (1+rrs+rlr.size) rk (ref rlr (right (left y))) (ref rr (right y)))
          | _, _ => nil
      else fork (1+ls+rs) k (ref l x) (ref r y)

theorem turnR_ok (hl : l.Balanced) (hr : r.Balanced)
    (cl : Mark old l x a) (cr : Mark old r y b) (k : Key M) :
    Rotation old (Impl.balanceR! k () l r) (a+b+3) (turnR k l r x y) := by
  fun_cases Impl.balanceR! k () l r
  case case1 =>
    exact ⟨rfl,.node (.leaf (c := 0)) (.leaf (c := 0)) (by omega),(show 1 ≤ 3 by decide),(show 4 ≤ 12 by decide)⟩
  case case2 =>
    exact ⟨rfl,.node (.leaf (c := 0)) cr (by omega),(show 1 ≤ 3 by decide),(show 6 ≤ 12 by decide)⟩
  case case3 =>
    obtain ⟨_, _, _, rr, _⟩ := cr.split
    exact ⟨rfl,.node (.node (.leaf (c := 0)) (.leaf (c := 0)) (c := 1) (by omega)) rr
      (by omega),(show 2 ≤ 3 by decide),(show 8 ≤ 12 by decide)⟩
  case case4 =>
    exact ⟨rfl,.node (.node (.leaf (c := 0)) (.leaf (c := 0)) (c := 1) (by omega))
      (.node (.leaf (c := 0)) (.leaf (c := 0)) (c := 1) (by omega))
      (by omega),(show 3 ≤ 3 by decide),(show 10 ≤ 12 by decide)⟩
  case case5 =>
    obtain ⟨u,v,rl,rr,_⟩ := cr.split
    exact ⟨rfl,.node (.node (.leaf (c := 0)) rl (c := u+1) (by omega)) rr
      (by omega),(show 2 ≤ 3 by decide),(show 8 ≤ 12 by decide)⟩
  case case6 =>
    exact ⟨rfl,.node cl (.leaf (c := 0)) (by omega),(show 1 ≤ 3 by decide),(show 4 ≤ 12 by decide)⟩
  case case7 =>
    obtain ⟨u,v,rl,rr,_⟩ := cr.split
    simp only [turnR,probe, ↓reduceIte, *]
    exact ⟨rfl,.node (.node cl rl (c := a+u+1) (by omega)) rr
      (by omega),(show 2 ≤ 3 by decide),(show 8 ≤ 12 by decide)⟩
  case case8 =>
    obtain ⟨u,v,rl,rr,_⟩ := cr.split
    obtain ⟨q,w,rll,rlr,_⟩ := rl.split
    simp only [turnR,probe, ↓reduceIte, *]
    exact ⟨rfl,.node (.node cl rll (c := a+q+1) (by omega))
      (.node rlr rr (c := w+v+1) (by omega)) (by omega),(show 3 ≤ 3 by decide),(show 12 ≤ 12 by decide)⟩
  case case9 | case10 =>
    have := hl.one_le
    have sizes := hr.eq
    have ratio := hr.at_root
    simp only [Impl.BalancedAtRoot,Impl.size_leaf,delta] at *
    omega
  case case11 =>
    simp only [turnR,probe, ↓reduceIte, *]
    exact ⟨rfl,.node cl cr (by omega),(show 1 ≤ 3 by decide),(show 4 ≤ 12 by decide)⟩

end BeeKEMVariants.Dynamic.D1Dirty

module

public import Proofs.BeeKEMVariants.D1.Machine.Dirty

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Dirty

open D1Pool (Changes Delta row layout)
open HotRoster (Key)
open Std.DTreeMap.Internal

variable {M n a b c : ℕ}

variable {old l r : T M} {x y : Changes M}

def turnL (k : Key M) (l r : T M) (x y : Changes M) : Part M :=
  probe r fun r ↦ probe l fun l ↦
    match r,l with
    | .leaf,.leaf => fork 1 k nil nil
    | .leaf,.inner ls lk _ ll lr =>
      probe ll fun ll ↦ probe lr fun lr ↦
        match ll,lr with
        | .leaf,.leaf => fork 2 k (ref l x) nil
        | .leaf,.inner _ lrk _ _ _ => fork 3 lrk (fork 1 lk nil nil) (fork 1 k nil nil)
        | .inner ..,.leaf => fork 3 lk (ref ll (left x)) (fork 1 k nil nil)
        | .inner ..,.inner lrs _ _ _ _ =>
          fork (1+ls) lk (ref ll (left x)) (fork (1+lrs) k (ref lr (right x)) nil)
    | .inner rs _ _ _ _,.leaf => fork (1+rs) k nil (ref r y)
    | .inner rs _ _ _ _,.inner ls lk _ ll lr =>
      if ls > delta*rs then
        probe ll fun ll ↦ probe lr fun lr ↦
          match ll, lr with
          | .inner lls _ _ _ _, .inner lrs lrk _ lrl lrr =>
            if lrs < ratio*lls then
              fork (1+ls+rs) lk (ref ll (left x))
                (fork (1+rs+lrs) k (ref lr (right x)) (ref r y))
            else
              probe lrl fun lrl ↦ probe lrr fun lrr ↦
                fork (1+ls+rs) lrk
                  (fork (1+lls+lrl.size) lk (ref ll (left x)) (ref lrl (left (right x))))
                  (fork (1+rs+lrr.size) k (ref lrr (right (right x))) (ref r y))
          | _, _ => nil
      else fork (1+ls+rs) k (ref l x) (ref r y)

theorem turnL_ok (hl : l.Balanced) (hr : r.Balanced)
    (cl : Mark old l x a) (cr : Mark old r y b) (k : Key M) :
    Rotation old (Impl.balanceL! k () l r) (a+b+3) (turnL k l r x y) := by
  fun_cases Impl.balanceL! k () l r
  case case1 =>
    exact ⟨rfl,.node (.leaf (c := 0)) (.leaf (c := 0)) (by omega),(show 1 ≤ 3 by decide),(show 4 ≤ 12 by decide)⟩
  case case2 =>
    exact ⟨rfl,.node cl (.leaf (c := 0)) (by omega),(show 1 ≤ 3 by decide),(show 6 ≤ 12 by decide)⟩
  case case3 =>
    exact ⟨rfl,.node (.node (.leaf (c := 0)) (.leaf (c := 0)) (c := 1) (by omega))
      (.node (.leaf (c := 0)) (.leaf (c := 0)) (c := 1) (by omega))
      (by omega),(show 3 ≤ 3 by decide),(show 10 ≤ 12 by decide)⟩
  case case4 =>
    obtain ⟨_, _, ll, _, _⟩ := cl.split
    exact ⟨rfl,.node ll (.node (.leaf (c := 0)) (.leaf (c := 0)) (c := 1) (by omega))
      (by omega),(show 2 ≤ 3 by decide),(show 8 ≤ 12 by decide)⟩
  case case5 =>
    obtain ⟨u, v, ll, lr, _⟩ := cl.split
    exact ⟨rfl,.node ll (.node lr (.leaf (c := 0)) (c := v+1) (by omega))
      (by omega),(show 2 ≤ 3 by decide),(show 8 ≤ 12 by decide)⟩
  case case6 =>
    exact ⟨rfl,.node (.leaf (c := 0)) cr (by omega),(show 1 ≤ 3 by decide),(show 4 ≤ 12 by decide)⟩
  case case7 =>
    obtain ⟨u,v,ll,lr,_⟩ := cl.split
    simp only [turnL,probe, ↓reduceIte, *]
    exact ⟨rfl,.node ll (.node lr cr (c := v+b+1) (by omega))
      (by omega),(show 2 ≤ 3 by decide),(show 8 ≤ 12 by decide)⟩
  case case8 =>
    obtain ⟨u,v,ll,lr,_⟩ := cl.split
    obtain ⟨q,w,lrl,lrr,_⟩ := lr.split
    simp only [turnL,probe, ↓reduceIte, *]
    exact ⟨rfl,.node (.node ll lrl (c := u+q+1) (by omega))
      (.node lrr cr (c := w+b+1) (by omega)) (by omega),(show 3 ≤ 3 by decide),(show 12 ≤ 12 by decide)⟩
  case case9 | case10 =>
    have := hr.one_le
    have sizes := hl.eq
    have ratio := hl.at_root
    simp only [Impl.BalancedAtRoot,Impl.size_leaf,delta] at *
    omega
  case case11 =>
    simp only [turnL,probe, ↓reduceIte, *]
    exact ⟨rfl,.node cl cr (by omega),(show 1 ≤ 3 by decide),(show 4 ≤ 12 by decide)⟩

end BeeKEMVariants.Dynamic.D1Dirty

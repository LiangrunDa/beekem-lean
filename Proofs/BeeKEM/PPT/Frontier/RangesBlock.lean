module

public import Proofs.BeeKEM.PPT.Frontier.RangesBase
public import Proofs.BeeKEM.PPT.Frontier.RangesSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranges

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Levels Levels.Online

def atomBans (M Q j x l : Nat) : Bool :=
  let a := atom M Q j
  decide (a.1.val = x) &&
    if l = 0 then a.2.1 else
      decide (a.2.2.1.val < l) || (decide (a.2.2.2.1.val < l) && decide (l ≤ a.2.2.2.2.val))

def banned (M Q d j x l : Nat) : Bool :=
  match d with
  | 0 => false
  | d+1 => atomBans M Q j x l || banned M Q d (j / radix M Q) x l

private theorem atomBans_iff (M Q j : Nat) (b : User M) (l : Nat) :
    atomBans M Q j b.val l = true ↔
      (atom M Q j).1 = b ∧ RunBook.Atom.blocks (atom M Q j) l := by
  by_cases eq : l = 0 <;> simp [atomBans,RunBook.Atom.blocks,eq,Fin.val_inj]

theorem banned_iff (M Q d j : Nat) (b : User M) (l : Nat) :
    banned M Q d j b.val l = true ↔ RunBook.denies (book M Q d j) b l := by
  induction d generalizing j with
  | zero => simp [banned,RunBook.denies]
  | succ d ih =>
    rw [banned,Bool.or_eq_true,atomBans_iff,ih]
    simp only [RunBook.denies,book,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ]

variable {A : Type} {enc : A ↪ Word} {m q j x l : A → Nat}

private theorem atomBans_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun a ↦ atomBans (m a) (q a) (j a) (x a) (l a)) enc encBool := by
  have users := unary_add' hm (.const 1)
  have base := unary_add' hq (.const 2)
  have y := unary_div' hj users
  have z := unary_div' y (.const 2)
  have front := (unary_mod' y (.const 2)).decide_eq' (.const 1)
  have tail := unary_lt' (unary_mod' z base) hl
  have lo := unary_div' z base
  have inside := bool_and' (unary_lt' (unary_mod' lo base) hl)
    (unary_le' hl (unary_mod' (unary_div' lo base) base))
  exact bool_and' ((unary_mod' hj users).decide_eq' hx)
    ((hl.decide_eq' (.const 0)).ite_decide front (bool_or' tail inside))

@[fun_prop] theorem banned_time (d : Nat) (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun a ↦ banned (m a) (q a) d (j a) (x a) (l a)) enc encBool := by
  induction d generalizing j with
  | zero => exact .const false
  | succ d ih =>
    exact bool_or' (atomBans_time hm hq hj hx hl) (ih (unary_div' hj (radix_time hm hq)))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranges

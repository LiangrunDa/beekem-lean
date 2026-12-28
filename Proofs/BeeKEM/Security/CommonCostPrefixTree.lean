module

public import Proofs.BeeKEM.Security.CommonPrefixProcessor
public import Proofs.BeeKEM.Security.LinearPoolWideLayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter

open Cost (Tick)

variable {U : Type} {P : Suite} {t : Tree U P} {q : Nat}

def prepend : Tree U P → List P.PK → Tick (List P.PK)
  | .empty, xs | .tomb _, xs => ⟨xs,2⟩
  | .leaf _ pk, xs => ⟨pk::xs,3⟩
  | .node _ _ [v], xs => ⟨v.pk::xs,5⟩
  | .node a b _, xs =>
    let r := prepend b xs
    let l := prepend a r.value
    ⟨l.value,l.steps+r.steps+5⟩

theorem prepend_value (t : Tree U P) (xs : List P.PK) :
    (prepend t xs).value = t.resolve ++ xs := by
  induction t generalizing xs with
  | node a b v l r =>
    match v with
    | [_] => rfl
    | [] | _ :: _ :: _ =>
      simp only [prepend,Tree.resolve,l,r,List.append_assoc]
  | _ => rfl

theorem prepend_steps (perfect : t.Perfect) (xs : List P.PK) :
    (prepend t xs).steps + 5 ≤ 2 ^ t.depth * 10 := by
  induction t generalizing xs with
  | node a b v l r =>
    have pow : 0 < 2 ^ a.depth := Nat.pow_pos (by decide)
    rw [Tree.depth,Nat.pow_succ]
    match v with
    | [_] =>
      rw [prepend]
      dsimp only
      omega
    | [] | _ :: _ :: _ =>
      have hl := l perfect.1 (prepend b xs).value
      have hr := r perfect.2.1 xs
      rw [← perfect.2.2] at hr
      simp only [prepend]
      omega
  | _ => simp [prepend,Tree.depth]

variable [DecidableEq U] (u : U)

def info : Tree U P → Tick (Option P.PK × Nat)
  | .empty | .tomb _ => ⟨(none,0),3⟩
  | .leaf a p => ⟨(if u = a then some p else none,0),5⟩
  | .node a b _ =>
    let l := info a
    let r := info b
    ⟨(l.value.1.or r.value.1,l.value.2+1),l.steps+r.steps+6⟩

theorem info_value (t : Tree U P) : (info u t).value = (t.key u,t.depth) := by
  induction t with
  | node _ _ _ l r => simp only [info,l,r,Tree.key,Tree.depth]
  | _ => rfl

theorem info_steps (perfect : t.Perfect) :
    (info u t).steps + 6 ≤ 2 ^ t.depth * 11 := by
  induction t with
  | node _ _ _ l r =>
    have hl := l perfect.1
    have hr := r perfect.2.1
    rw [← perfect.2.2] at hr
    simp only [info,Tree.depth,Nat.pow_succ]
    omega
  | _ => simp [info,Tree.depth]

omit [DecidableEq U] in
theorem leaves (fit : Security.Fits t (q+1)) : 2 ^ t.depth ≤ 2 * (q+2) := by
  have high : t.depth ≤ Nat.clog 2 (q+3) := by
    rw [fit.height]
    exact Nat.clog_mono_right 2 (Nat.succ_le_succ fit.used)
  by_cases zero : t.depth = 0
  · rw [zero,pow_zero]
    omega
  have lt := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sub_le_sub_right high 1)).trans_lt
      (Nat.pow_pred_clog_lt_self 2 (show 1 < q+3 by omega))
  have eq : t.depth = t.depth - 1 + 1 := by omega
  rw [eq,Nat.pow_succ]
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter

module

public import Proofs.BeeKEM.Security.PhasePlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open IdealSecret

variable {U : Type} {P : Suite} {n lo d q k : Nat}

def cap (q k : Nat) := min k (q+1)

theorem cap_le (q k : Nat) : cap q k ≤ q+1 := min_le_right _ _

theorem cap_pos (q : Nat) (pos : 1 ≤ k) : 1 ≤ cap q k := le_min pos (Nat.succ_pos _)

theorem large {g : DAG} {qs : List (Query U)} (lt : qs.length < k) (ok : BeePred g k qs)
    (t : Nat) : BeePred g t qs := by
  intro a n c hc x s hs o ho
  rcases ok a n c hc x s hs o ho with ⟨_,_,chain,_⟩ | pcs | ⟨_,_,chain,_⟩
  · exact False.elim (lt.not_ge (Cost.chain_length chain))
  · exact Or.inr (Or.inl pcs)
  · exact False.elim (lt.not_ge (Cost.chain_length chain))

theorem pred_cap (g : DAG) (k : Nat) {qs : List (Query U)} (len : qs.length ≤ q) :
    BeePred g k qs ↔ BeePred g (cap q k) qs := by
  rcases le_or_gt k (q+1) with h|h
  · rw [cap,min_eq_left h]
  · rw [cap,min_eq_right h.le]
    exact ⟨fun ok ↦ large (by omega) ok _,fun ok ↦ large (by omega) ok _⟩

theorem accept_cap (k : Nat) (b : Bool) {t : Transcript U} (len : t.log.length ≤ q) :
    Game.Accept k b t ↔ Game.Accept (cap q k) b t :=
  and_congr_left' (pred_cap _ _ len)

theorem wins_cap (k : Nat) (b : Bool) {t : Transcript U} (len : t.log.length ≤ q) :
    Game.Wins k b t ↔ Game.Wins (cap q k) b t :=
  and_congr_left' (pred_cap _ _ len)

def trim (q : Nat) (p : Fin lo → Bits n) : Fin (min lo q) → Bits n :=
  fun i ↦ p ⟨i.val,lt_of_lt_of_le i.isLt (min_le_left _ _)⟩

theorem send_trim (lo hi : Nat) {j : Nat} (lt : j < q) (r : Request U) :
    send lo hi j r = send (min lo q) (min hi q) j r := by
  cases r with
  | challenge =>
    simp only [send]
    split <;> split <;> first | rfl | omega
  | _ => rfl

theorem respond_trim (p : Fin lo → Bits n) {j : Nat} (lt : j < q) (r : Request U)
    (a : Answer U P n) : respond p j r a = respond (trim q p) j r a := by
  cases r with
  | challenge =>
    rcases a with y | (_ | z)
    · rfl
    · rfl
    · simp only [respond]
      split <;> split <;> first | rfl | omega
  | _ => rfl

variable [DecidableEq U]

theorem check_cap (g : DAG) (k : Nat) {qs : List (Query U)} (len : qs.length ≤ q) :
    (Cost.check g k qs).value = (Cost.check g (cap q k) qs).value :=
  Bool.eq_iff_iff.mpr (by rw [Cost.check_iff,Cost.check_iff,pred_cap g k len])

theorem wrap_cap (k hi : Nat) (p : Fin lo → Bits n) (g : Seen U P) {qs : List (Query U)}
    (j : Nat) {a : Play U P n} (limit : a.Within d) (room : qs.length + d ≤ q) :
    wrap k hi p g qs j a = wrap (cap q k) hi p g qs j a := by
  induction a generalizing g qs j d with
  | stop =>
    rw [wrap,wrap,check_cap _ k (q := q) (by rw [List.length_reverse]; omega)]
  | ask r f ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [wrap,wrap]
      congr 1
      funext y
      exact ih _ _ _ (limit _) (by rw [List.length_cons]; omega)

theorem wrap_trim (k hi : Nat) (p : Fin lo → Bits n) (g : Seen U P) (qs : List (Query U))
    {j : Nat} {a : Play U P n} (limit : a.Within d) (room : j + d ≤ q) :
    wrap k hi p g qs j a = wrap k (min hi q) (trim q p) g qs j a := by
  induction a generalizing g qs j d with
  | stop => rfl
  | ask r f ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      have lt : j < q := by omega
      rw [wrap,wrap,send_trim lo hi lt]
      congr 1
      funext y
      rw [respond_trim p lt]
      have unit : r.cost ≤ 1 := by cases r <;> simp [Request.cost]
      exact ih _ _ _ (limit _) (by omega)

theorem player_cap (k hi : Nat) (p : Fin lo → Bits n) {A : Player U P n}
    (limit : Game.QueryBound A q) :
    player k hi p A = player (cap q k) hi p A :=
  funext fun y ↦ wrap_cap k hi p none 0 (limit y) (by simp)

theorem player_trim (k hi : Nat) (p : Fin lo → Bits n) {A : Player U P n}
    (limit : Game.QueryBound A q) :
    player k hi p A = player k (min hi q) (trim q p) A :=
  funext fun y ↦ wrap_trim k hi p none [] (limit y) (by simp)

theorem player_finite (k hi : Nat) (p : Fin lo → Bits n) {A : Player U P n}
    (limit : Game.QueryBound A q) :
    player k hi p A = player (cap q k) (min hi q) (trim q p) A :=
  (player_cap k hi p limit).trans (player_trim _ _ _ limit)

end Proofs.BeeKEM.Security.Live.Phase

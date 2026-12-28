module

public import Proofs.BeeKEM.Trace
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {t : Tree U P}

def occupied : Tree U P → Nat
  | .empty => 0
  | .tomb _ | .leaf _ _ => 1
  | .node a b _ => occupied a + occupied b

theorem capacity (ht : t.Perfect) :
    occupied t ≤ 2 ^ t.depth ∧ (t.space = true ↔ occupied t < 2 ^ t.depth) := by
  induction t with
  | node a b w ia ib =>
    have ha := ia ht.1
    have hb := ib ht.2.1
    rw [Tree.space, Bool.or_eq_true, occupied, Tree.depth, Nat.pow_succ, ha.2, hb.2]
    rw [ht.2.2] at ha ⊢
    omega
  | _ => simp [occupied, Tree.depth, Tree.space]

theorem occupied_vacant (d : Nat) : occupied (Tree.vacant (U := U) (P := P) d) = 0 := by
  induction d <;> simp_all [Tree.vacant, occupied]

theorem occupied_grow (t : Tree U P) : occupied t.grow = occupied t := by
  unfold Tree.grow
  split <;> simp [occupied, occupied_vacant]

theorem occupied_fill (h : t.space = true) (u : U) (pk : P.PK) :
    occupied (t.fill u pk) = occupied t + 1 := by
  induction t with
  | empty => rfl
  | node a b w ia ib =>
    rw [Tree.space, Bool.or_eq_true] at h
    rw [Tree.fill]
    split_ifs with hb ha
    · rw [occupied, occupied, ib hb, Nat.add_assoc]
    · rw [occupied, occupied, ia ha, Nat.add_right_comm]
    · exact (h.elim ha hb).elim
  | _ => contradiction

theorem occupied_add (t : Tree U P) (u : U) (pk : P.PK) :
    occupied (t.addMember u pk) = occupied t + 1 := by
  rw [Tree.addMember, occupied_grow, occupied_fill t.grow_space, occupied_grow]

theorem clog_succ_le (n : Nat) : Nat.clog 2 (n + 1) ≤ Nat.clog 2 n + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_succ]
  have h := Nat.le_pow_clog (b := 2) (by decide) n
  have pos := Nat.pow_pos (by decide : 0 < 2) (n := Nat.clog 2 n)
  omega

theorem depth_add {n : Nat} (ht : t.Perfect) (hn : occupied t = n)
    (hd : t.depth = Nat.clog 2 (n + 1)) (u : U) (pk : P.PK) :
    (t.addMember u pk).depth = Nat.clog 2 (n + 2) := by
  have space := (capacity ht).2.mpr (by
    rw [hn, hd]
    exact Nat.le_pow_clog (by decide) (n + 1))
  have fill := capacity (Tree.perfect_fill ht u pk)
  rw [occupied_fill space, hn, Tree.depth_fill, hd] at fill
  have hg : t.grow = t := by simp [Tree.grow, space]
  rw [Tree.addMember, hg, Tree.grow]
  split
  · rename_i h
    rw [Tree.depth_fill, hd]
    exact (Nat.clog_eq_clog_succ_iff (by decide)).mpr (fill.2.mp h).ne'
  · rename_i h
    rw [Tree.depth, Tree.depth_fill, hd]
    have he := le_antisymm (le_of_not_gt (mt fill.2.mpr h)) fill.1
    have lt := (Nat.clog_lt_clog_succ_iff (by decide : 1 < 2)).mpr he
    exact le_antisymm lt (clog_succ_le _)

def additions : List (Action U P) → Nat
  | [] => 0
  | .add .. :: as => additions as + 1
  | _ :: as => additions as

variable [DecidableEq U]

theorem occupied_remove (t : Tree U P) (u : U) :
    occupied (t.removeMember u) = occupied t := by
  induction t with
  | node l r w il ir => rw [Tree.removeMember]; split <;> simp [occupied, il, ir]
  | leaf => rw [Tree.removeMember]; split <;> rfl
  | _ => rfl

theorem occupied_install (t : Tree U P) (u : U) (m : Patch P) :
    occupied (t.install u m) = occupied t := by
  induction t generalizing m with
  | node l r w il ir => rw [Tree.install]; split_ifs <;> simp [occupied, il, ir]
  | leaf => rw [Tree.install]; split <;> rfl
  | _ => rfl

theorem run_shape (K : Keys P) (as : List (Action U P)) (ht : t.Perfect)
    (hd : t.depth = Nat.clog 2 (occupied t + 1)) :
    let t' := Trace.run K t as
    t'.Perfect ∧ occupied t' = occupied t + additions as ∧
      t'.depth = Nat.clog 2 (occupied t' + 1) := by
  induction as generalizing t with
  | nil => exact ⟨ht, rfl, hd⟩
  | cons a as ih =>
    cases a with
    | add _ x pk =>
      have hd' := depth_add ht rfl hd x pk
      have step := ih (Tree.perfect_add ht x pk) (by rw [occupied_add]; exact hd')
      refine ⟨step.1, ?_, step.2.2⟩
      change occupied (Trace.run K (t.addMember x pk) as) = _
      rw [step.2.1, occupied_add, additions]
      omega
    | remove _ x =>
      have step := ih (Tree.perfect_remove ht x) (by rw [Tree.depth_remove, occupied_remove, hd])
      rw [occupied_remove] at step
      exact step
    | update u τ =>
      let m := (t.plan K u τ).path
      have step := ih (Tree.perfect_install ht u m)
        (by rw [Tree.depth_install, occupied_install, hd])
      rw [occupied_install] at step
      exact step

theorem depth_run (K : Keys P) (creator : U) (pk : P.PK) (as : List (Action U P)) :
    (Trace.run K (.createGroup creator pk) as).depth = Nat.clog 2 (additions as + 2) := by
  have h := run_shape K as (Tree.wellFormed_create (K := K) creator pk).perfect
    (Nat.clog_eq_one (n := 2) (by decide) (by decide)).symm
  dsimp only at h
  rw [h.2.2, h.2.1]
  change Nat.clog 2 (1 + additions as + 1) = _
  rw [Nat.add_comm 1]

theorem depth_run_le (K : Keys P) (creator : U) (pk : P.PK) {as : List (Action U P)} {n : Nat}
    (ha : additions as ≤ n) :
    (Trace.run K (.createGroup creator pk) as).depth ≤ Nat.clog 2 (n + 2) := by
  rw [depth_run]
  exact Nat.clog_mono_right 2 (Nat.add_le_add_right ha _)

theorem depth_run_count (K : Keys P) (creator : U) (pk : P.PK) (as : List (Action U P)) :
    let n := additions as
    (Trace.run K (.createGroup creator pk) as).depth =
      Nat.clog 2 (n + 1) + if 2 ^ Nat.clog 2 (n + 1) = n + 1 then 1 else 0 := by
  dsimp only
  rw [depth_run]
  split
  · rename_i h
    exact le_antisymm (clog_succ_le _) ((Nat.clog_lt_clog_succ_iff (by decide)).mpr h)
  · rename_i h
    exact ((Nat.clog_eq_clog_succ_iff (by decide)).mpr h).symm

theorem update_layers (K : Keys P) (creator : U) (pk : P.PK) (as : List (Action U P))
    (u : U) (τ : Tape P) :
    let t := Trace.run K (.createGroup creator pk) as
    (t.plan K u τ).path.layers.length = Nat.clog 2 (additions as + 2) := by
  have h := run_shape K as (Tree.wellFormed_create (K := K) creator pk).perfect
    (Nat.clog_eq_one (n := 2) (by decide) (by decide)).symm
  exact (Tree.plan_length h.1 u).trans (depth_run K creator pk as)

theorem depth_run_pow (K : Keys P) (creator : U) (pk : P.PK) {as : List (Action U P)}
    {d : Nat} (hp : additions as + 1 = 2 ^ d) :
    (Trace.run K (.createGroup creator pk) as).depth = d + 1 := by
  rw [depth_run_count]
  simp [hp, Nat.clog_pow 2 d (by decide)]

end Proofs.BeeKEM.Security

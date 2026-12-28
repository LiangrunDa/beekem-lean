module

public import Proofs.BeeKEM.Membership

@[expose] public section

namespace Proofs.BeeKEM

variable {P : Suite} {U : Type}

structure Tape (P : Suite) where
  key : Nat → P.PK
  dummy : Nat → P.PK
  coins : Nat → P.PK → P.Coins

structure Patch (P : Suite) where
  personal : P.PK
  layers : List (Version P)

def Patch.top (m : Patch P) : P.PK :=
  match m.layers with
  | [] => m.personal
  | v :: _ => v.pk

def Patch.down (m : Patch P) : Patch P := ⟨m.personal, m.layers.tail⟩

structure Plan (P : Suite) where
  path : Patch P
  checks : List (Trial P)

def Plan.Ok (w : Plan P) : Prop := ∀ e ∈ w.checks, e.ok

namespace Plan

variable {K : Keys P} {τ : Tape P} {n : Nat} {m : Plan P}

def extend (K : Keys P) (τ : Tape P) (n : Nat) (m : Plan P) (peers : List P.PK) : Plan P :=
  let a := m.path.top
  let b := τ.key n
  let qs := Version.targets (τ.dummy n) peers
  let v := Version.wrap a (K.sk a) b (K.sk b) qs (τ.coins n)
  ⟨⟨m.path.personal, v :: m.path.layers⟩,
    Version.trials (K.sk a) (K.sk b) qs (τ.coins n) ++ m.checks⟩

theorem ok_below {qs : List P.PK} (h : (m.extend K τ n qs).Ok) : m.Ok :=
  fun e he ↦ h e (List.mem_append_right _ he)

theorem linked {a b : Tree U P} (ha : a.root = some m.path.top)
    (ok : (m.extend K τ n b.resolve).Ok) :
    Tree.Linked K a b ((m.extend K τ n b.resolve).path.layers.take 1) := by
  intro v hv q hq
  simp only [extend, List.take_succ_cons, List.take_zero, List.cons.injEq] at hv
  obtain ⟨rfl, _⟩ := hv
  apply Version.unlock_wrap
  · exact fun e he ↦ ok e (List.mem_append_left _ he)
  · simpa [Tree.resolve_of_root ha] using hq

end Plan

namespace Tree

variable {K : Keys P} {τ : Tape P} {t l r : Tree U P} {vs : List (Version P)}

theorem Linked.swap (h : Linked K l r vs) : Linked K r l vs := by
  intro v hv p hp
  exact h v hv p (by simpa [List.mem_append, or_comm] using hp)

variable [DecidableEq U]

def plan (K : Keys P) (u : U) (τ : Tape P) : Tree U P → Plan P
  | .node a b _ =>
    if a.key u = none then
      (b.plan K u τ).extend K τ (a.depth + 1) a.resolve
    else
      (a.plan K u τ).extend K τ (a.depth + 1) b.resolve
  | _ => ⟨⟨τ.key 0, []⟩, []⟩

def install (u : U) (m : Patch P) : Tree U P → Tree U P
  | .leaf a p => if u = a then .leaf a m.personal else .leaf a p
  | .node a b w =>
    if a.key u = none then
      if b.key u = none then .node a b w
      else .node a (b.install u m.down) (m.layers.take 1)
    else .node (a.install u m.down) b (m.layers.take 1)
  | x => x

def update (K : Keys P) (u : U) (τ : Tape P) (t : Tree U P) : Tree U P :=
  t.install u (t.plan K u τ).path

@[simp] theorem plan_top (t : Tree U P) (u : U) :
    (t.plan K u τ).path.top = τ.key t.depth := by
  cases t with
  | node => rw [plan]; split <;> rfl
  | _ => rfl

@[simp] theorem plan_personal (t : Tree U P) (u : U) :
    (t.plan K u τ).path.personal = τ.key 0 := by
  induction t with
  | node l r w il ir => rw [plan]; split <;> simp [Plan.extend, il, ir]
  | _ => rfl

@[simp] theorem plan_length (ht : t.Perfect) (u : U) :
    (t.plan K u τ).path.layers.length = t.depth := by
  induction t with
  | node l r w il ir =>
    rw [plan]
    split <;> simp [Plan.extend, il ht.1, ir ht.2.1, depth, ht.2.2]
  | _ => rfl

theorem key_install (t : Tree U P) (u x : U) (m : Patch P) :
    (t.install u m).key x =
      if x = u ∧ t.key u ≠ none then some m.personal else t.key x := by
  induction t generalizing m with
  | leaf a p => rw [install]; split_ifs <;> simp_all [key]
  | node a b vs ia ib =>
    rw [install]
    by_cases h : x = u
    · subst x
      cases hl : a.key u <;> cases hr : b.key u <;> simp [key, hl, hr, ia, ib, Patch.down]
    · split_ifs <;> simp_all [key]
  | _ => simp [install, key]

@[simp] theorem depth_install (t : Tree U P) (u : U) (m : Patch P) :
    (t.install u m).depth = t.depth := by
  induction t generalizing m with
  | leaf => rw [install]; split <;> rfl
  | node l r w il ir => rw [install]; split_ifs <;> simp [depth, il]
  | _ => rfl

theorem perfect_install (ht : t.Perfect) (u : U) (m : Patch P) : (t.install u m).Perfect := by
  induction t generalizing m with
  | leaf => rw [install]; split <;> trivial
  | node l r w il ir =>
    rw [install]
    split_ifs
    · exact ht
    · exact ⟨ht.1, ir ht.2.1 _, by rw [depth_install]; exact ht.2.2⟩
    · exact ⟨il ht.1 _, ht.2.1, by rw [depth_install]; exact ht.2.2⟩
  | _ => trivial

variable {u : U}

theorem key_update (h : t.Member u) (x : U) :
    (t.update K u τ).key x = if x = u then some (τ.key 0) else t.key x := by
  obtain ⟨p, hp⟩ := h
  simp [update, key_install, hp]

theorem root_update (h : t.Member u) : (t.update K u τ).root = some (τ.key t.depth) := by
  obtain ⟨p, hp⟩ := h
  cases t with
  | leaf a q => simp_all [key, update, install, root, depth]
  | node a b vs =>
    cases hl : a.key u with
    | none =>
      have hr : b.key u = some p := by simpa [key, hl] using hp
      simp only [update, plan, install, hl, hr, reduceCtorEq, ↓reduceIte]
      rfl
    | some q => simp [update, plan, install, hl, Plan.extend, root, Version.wrap, depth]
  | _ => contradiction

theorem valid_update (ht : t.Valid K) (h : t.Member u) (ok : (t.plan K u τ).Ok) :
    (t.update K u τ).Valid K := by
  induction t with
  | empty | tomb => obtain ⟨_, hh⟩ := h; contradiction
  | leaf a q => rw [update, install]; split <;> trivial
  | node a b vs ia ib =>
    obtain ⟨p, hp⟩ := h
    rw [update, plan, install]
    rw [plan] at ok
    cases hl : a.key u with
    | none =>
      have hr : b.key u = some p := by simpa [key, hl] using hp
      have hm : b.Member u := ⟨p, hr⟩
      simp only [hl, hr, reduceCtorEq, ↓reduceIte] at ok ⊢
      have hb : (b.update K u τ).root = some (b.plan K u τ).path.top := by
        rw [plan_top, root_update hm]
      exact ⟨ht.1, ib ht.2.1 hm (Plan.ok_below ok), (Plan.linked hb ok).swap⟩
    | some q =>
      have hm : a.Member u := ⟨q, hl⟩
      simp only [hl, reduceCtorEq, ↓reduceIte] at ok ⊢
      have ha : (a.update K u τ).root = some (a.plan K u τ).path.top := by
        rw [plan_top, root_update hm]
      exact ⟨ia ht.1 hm (Plan.ok_below ok), ht.2.1, Plan.linked ha ok⟩

theorem update_correct (ht : t.Valid K) (h : t.Member u) (ok : (t.plan K u τ).Ok) :
    (t.update K u τ).root = some (τ.key t.depth) ∧
    ∀ x p, t.key x = some p →
      (t.update K u τ).decryptSecret x (K.sk (if x = u then τ.key 0 else p)) =
        some (K.sk (τ.key t.depth)) := by
  refine ⟨root_update h, fun x p hx ↦ ?_⟩
  have hx' : (t.update K u τ).key x = some (if x = u then τ.key 0 else p) := by
    rw [key_update h, hx]
    split <;> rfl
  rw [decrypt_correct (valid_update ht h ok) hx', secret, root_update h]
  rfl

end Tree
end Proofs.BeeKEM

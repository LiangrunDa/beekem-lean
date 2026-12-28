module

public import Proofs.BeeKEM.Crypto

@[expose] public section

namespace Proofs.BeeKEM

inductive Tree (U : Type) (P : Suite) where
  | empty
  | tomb (id : U)
  | leaf (id : U) (pk : P.PK)
  | node (left right : Tree U P) (versions : List (Version P))

namespace Tree

variable {P : Suite} {U : Type}

def root : Tree U P → Option P.PK
  | .leaf _ p => some p
  | .node _ _ [v] => some v.pk
  | _ => none

def secret (K : Keys P) (t : Tree U P) : Option P.SK := t.root.map K.sk

def resolve : Tree U P → List P.PK
  | .empty | .tomb _ => []
  | .leaf _ p => [p]
  | .node _ _ [v] => [v.pk]
  | .node l r _ => l.resolve ++ r.resolve

def Linked (K : Keys P) (l r : Tree U P) (vs : List (Version P)) : Prop :=
  ∀ v, vs = [v] → ∀ p ∈ l.resolve ++ r.resolve, v.unlock p (K.sk p) = some (K.sk v.pk)

def Valid (K : Keys P) : Tree U P → Prop
  | .node l r vs => l.Valid K ∧ r.Valid K ∧ Linked K l r vs
  | _ => True

variable {K : Keys P} {l r : Tree U P} {vs : List (Version P)}

theorem valid_blank (hl : l.Valid K) (hr : r.Valid K) : (node l r []).Valid K :=
  ⟨hl, hr, by simp [Linked]⟩

theorem valid_conflict (hl : l.Valid K) (hr : r.Valid K) (a b : Version P) :
    (node l r (a :: b :: vs)).Valid K :=
  ⟨hl, hr, by simp [Linked]⟩

abbrev Cursor (P : Suite) := P.PK × P.SK

def step (versions : List (Version P)) (c : Cursor P) : Option (Cursor P) :=
  match versions with
  | [v] => (v.unlock c.1 c.2).map fun s ↦ (v.pk, s)
  | _ => some c

theorem step_correct (h : Linked K l r vs) {p : P.PK} (hp : p ∈ l.resolve ++ r.resolve) :
    ∃ q ∈ (node l r vs).resolve, step vs (p, K.sk p) = some (q, K.sk q) := by
  match vs with
  | [] => exact ⟨p, hp, rfl⟩
  | [v] => exact ⟨v.pk, by simp [resolve], by simp [step, h v rfl p hp]⟩
  | _ :: _ :: _ => exact ⟨p, hp, rfl⟩

inductive Path (t : Tree U P) : Tree U P → List (List (Version P)) → Prop where
  | here : Path t t []
  | left {a b w path} : Path t a path → Path t (.node a b w) (path ++ [w])
  | right {a b w path} : Path t b path → Path t (.node a b w) (path ++ [w])

def climb (path : List (List (Version P))) (c : Cursor P) : Option (Cursor P) :=
  path.foldl (fun acc w ↦ acc.bind (step w)) (some c)

theorem climb_correct {t a : Tree U P} {path} (h : Path t a path) (ha : a.Valid K)
    {p : P.PK} (hp : p ∈ t.resolve) :
    ∃ q ∈ a.resolve, climb path (p, K.sk p) = some (q, K.sk q) := by
  induction h with
  | here => exact ⟨p, hp, rfl⟩
  | left _ ih =>
    obtain ⟨q, hq, hclimb⟩ := ih ha.1
    obtain ⟨k, hk, hs⟩ := step_correct ha.2.2 (List.mem_append_left _ hq)
    exact ⟨k, hk, by unfold climb at *; simp [hclimb, hs]⟩
  | right _ ih =>
    obtain ⟨q, hq, hclimb⟩ := ih ha.2.1
    obtain ⟨k, hk, hs⟩ := step_correct ha.2.2 (List.mem_append_right _ hq)
    exact ⟨k, hk, by unfold climb at *; simp [hclimb, hs]⟩

theorem resolve_of_root {t : Tree U P} {p : P.PK} (h : t.root = some p) : t.resolve = [p] := by
  match t with
  | .node _ _ [] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => contradiction
  | .node _ _ [_] | .leaf _ _ => simp_all [root, resolve]

theorem decrypt_ancestor {t a : Tree U P} {path} (h : Path t a path) (ha : a.Valid K)
    {p q : P.PK} (hp : t.root = some p) (hq : a.root = some q) :
    climb path (p, K.sk p) = some (q, K.sk q) := by
  obtain ⟨k, hk, hc⟩ := climb_correct h ha (p := p) (by simp [resolve_of_root hp])
  rw [resolve_of_root hq, List.mem_singleton] at hk
  exact hk ▸ hc

variable [DecidableEq U]

def key (u : U) : Tree U P → Option P.PK
  | .leaf a p => if u = a then some p else none
  | .node l r _ => (l.key u).or (r.key u)
  | _ => none

def Member (t : Tree U P) (u : U) : Prop := ∃ p, t.key u = some p

def derive (u : U) (s : P.SK) : Tree U P → Option (Cursor P)
  | .leaf a p => if u = a then some (p, s) else none
  | .node l r w => ((l.derive u s).or (r.derive u s)).bind (step w)
  | _ => none

def decryptSecret (t : Tree U P) (u : U) (s : P.SK) : Option P.SK :=
  t.root.bind fun _ ↦ (t.derive u s).map Prod.snd

theorem derive_absent {t : Tree U P} {u : U} (h : t.key u = none) (s : P.SK) :
    t.derive u s = none := by
  induction t with
  | node l r w ihl ihr =>
    cases hl : l.key u with
    | none =>
      have hr : r.key u = none := by simpa [key, hl] using h
      simp [derive, ihl hl, ihr hr]
    | some p => simp [key, hl] at h
  | leaf a p => simp_all [derive, key]
  | _ => rfl

theorem derive_correct {t : Tree U P} (ht : t.Valid K) {u : U} {p : P.PK}
    (h : t.key u = some p) :
    ∃ q ∈ t.resolve, t.derive u (K.sk p) = some (q, K.sk q) := by
  induction t with
  | empty | tomb => contradiction
  | leaf a k =>
    simp [key] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨k, by simp [resolve], by simp [derive]⟩
  | node l r w ihl ihr =>
    cases hl : l.key u with
    | none =>
      have hr : r.key u = some p := by simpa [key, hl] using h
      obtain ⟨q, hq, hd⟩ := ihr ht.2.1 hr
      obtain ⟨k, hk, hs⟩ := step_correct ht.2.2 (List.mem_append_right _ hq)
      exact ⟨k, hk, by simp [derive, derive_absent hl, hd, hs]⟩
    | some a =>
      have hh : l.key u = some p := by simpa [key, hl] using h
      obtain ⟨q, hq, hd⟩ := ihl ht.1 hh
      obtain ⟨k, hk, hs⟩ := step_correct ht.2.2 (List.mem_append_left _ hq)
      exact ⟨k, hk, by simp [derive, hd, hs]⟩

theorem decrypt_correct {t : Tree U P} (ht : t.Valid K) {u : U} {p : P.PK}
    (h : t.key u = some p) : t.decryptSecret u (K.sk p) = t.secret K := by
  obtain ⟨k, hk, hd⟩ := derive_correct ht h
  cases hr : t.root with
  | none => simp [decryptSecret, secret, hr]
  | some q =>
    rw [resolve_of_root hr, List.mem_singleton] at hk
    simp [decryptSecret, secret, hr, hd, hk]

theorem decrypt_absent {t : Tree U P} {u : U} (h : t.key u = none) (s : P.SK) :
    t.decryptSecret u s = none := by
  simp [decryptSecret, derive_absent h]

end Tree
end Proofs.BeeKEM

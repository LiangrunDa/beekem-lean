module

public import Proofs.BeeKEM.Security.LayerShape
public import Proofs.BeeKEM.Security.Splice

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {t l r : Tree U P} {w : List (Version P)}
  {x u : U} {p : P.PK} {j : Nat} {τ : Tape P} {m : Patch P}
  {issued : Nat → P.PK → Prop}

def PathLevels (issued : Nat → P.PK → Prop) (m : Patch P) : Prop :=
  issued 0 m.personal ∧ ∀ i v, m.layers.reverse[i]? = some v → issued (i + 1) v.pk

def Levels (issued : Nat → P.PK → Prop) : Tree U P → Prop
  | .empty | .tomb _ => True
  | .leaf _ p => issued 0 p
  | .node l r w => Levels issued l ∧ Levels issued r ∧ ∀ v ∈ w, issued (l.depth + 1) v.pk

namespace PathLevels

theorem down (h : PathLevels issued m) : PathLevels issued m.down := by
  refine ⟨h.1, ?_⟩
  intro i v he
  apply h.2 i v
  change m.layers.tail.reverse[i]? = some v at he
  cases eq : m.layers with
  | nil => simp [eq] at he
  | cons a vs =>
    simp only [eq, List.tail_cons] at he
    rw [List.reverse_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).choose]
    exact he

theorem top (h : PathLevels issued m) (len : m.layers.length = j + 1) :
    ∀ v ∈ m.layers.take 1, issued (j + 1) v.pk := by
  intro v hv
  apply h.2 j v
  rw [List.getElem?_reverse (by omega), len, show j + 1 - 1 - j = 0 by omega]
  cases eq : m.layers with
  | nil => simp [eq] at hv
  | cons a vs =>
    obtain rfl : v = a := by simpa [eq] using hv
    rfl

theorem plan [DecidableEq U] (perfect : t.Perfect) (K : Keys P) (u : U)
    (key : ∀ d ≤ t.depth, issued d (τ.key d)) : PathLevels issued (t.plan K u τ).path := by
  refine ⟨by rw [Tree.plan_personal]; exact key 0 (Nat.zero_le _), ?_⟩
  intro i v he
  have lt := (List.getElem?_eq_some_iff.mp he).choose
  rw [List.length_reverse, Tree.plan_length perfect] at lt
  rw [Option.some.inj (he.symm.trans (plan_layer perfect K u τ lt))]
  exact key _ lt

end PathLevels

namespace Levels

theorem blank (hl : Levels issued l) (hr : Levels issued r) :
    Levels issued (.node l r []) := ⟨hl, hr, by simp⟩

theorem create (u : U) (hp : issued 0 p) :
    Levels issued (Tree.createGroup u p) := blank hp (by trivial)

theorem vacant (n : Nat) : Levels issued (Tree.vacant (U := U) n) := by
  induction n with
  | zero => trivial
  | succ _ ih => exact blank ih ih

theorem grow (h : Levels issued t) : Levels issued t.grow := by
  unfold Tree.grow
  split
  · exact h
  · exact blank h (vacant _)

theorem fill (h : Levels issued t) (u : U) (hp : issued 0 p) :
    Levels issued (t.fill u p) := by
  induction t with
  | empty => exact hp
  | node a b vs ia ib =>
    rw [Tree.fill]
    split_ifs
    · exact blank h.1 (ib h.2.1)
    · exact blank (ia h.1) h.2.1
    · exact h
  | _ => exact h

theorem add (h : Levels issued t) (u : U) (hp : issued 0 p) :
    Levels issued (t.addMember u p) := (h.grow.fill u hp).grow

theorem resolve (h : Levels issued t) (perfect : t.Perfect) (hp : p ∈ t.resolve) :
    ∃ d ≤ t.depth, issued d p := by
  induction t with
  | leaf _ _ =>
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨0, Nat.zero_le _, h⟩
  | node a b vs ia ib =>
    have sub (mem : p ∈ a.resolve ++ b.resolve) : ∃ d ≤ a.depth + 1, issued d p := by
      rcases List.mem_append.mp mem with ha | hb
      · obtain ⟨d, le, source⟩ := ia h.1 perfect.1 ha
        exact ⟨d, Nat.le_succ_of_le le, source⟩
      · obtain ⟨d, le, source⟩ := ib h.2.1 perfect.2.1 hb
        exact ⟨d, Nat.le_succ_of_le (le.trans_eq perfect.2.2.symm), source⟩
    match vs with
    | [v] =>
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨_, le_rfl, h.2.2 v (List.mem_singleton_self _)⟩
    | [] | _ :: _ :: _ => exact sub hp
  | _ => contradiction

theorem mergeNode (hl : Levels issued l) (hr : Levels issued r)
    (old : ∀ v ∈ w, issued (l.depth + 1) v.pk) (ds : List P.PK)
    {fresh : Option (Version P)} (new : ∀ v, fresh = some v → issued (l.depth + 1) v.pk) :
    Levels issued (Tree.mergeNode l r w ds fresh) := by
  obtain ⟨z, hz, src⟩ := mergeNode_sources l r w ds fresh
  rw [hz]
  exact ⟨hl, hr, fun v hv ↦ (src v hv).elim (old v) (new v)⟩

variable [DecidableEq U]

theorem sibling (h : Levels issued t) (u : U) (j : Nat) : Levels issued (siblingAt t u j) := by
  induction t with
  | node _ _ _ ia ib =>
    rw [siblingAt]
    split_ifs
    · exact h.1
    · exact ib h.2.1
    · exact h.2.1
    · exact ia h.1
  | _ => trivial

theorem peers (h : Levels issued t) (perfect : t.Perfect) (lt : j < t.depth)
    (peer : p ∈ layerPeers t u τ j) : p = τ.dummy (j+1) ∨ ∃ d ≤ j, issued d p := by
  by_cases missing : (siblingAt t u j).resolve = []
  · exact .inl (by simpa [layerPeers, Version.targets, missing] using peer)
  · obtain ⟨ok, depth⟩ := siblingAt_shape perfect u lt
    have resolved := (h.sibling u j).resolve (p := p) ok
      (by simpa [layerPeers, Version.targets, missing] using peer)
    exact .inr (by rwa [depth] at resolved)

theorem remove (h : Levels issued t) (u : U) : Levels issued (t.removeMember u) := by
  induction t with
  | leaf => rw [Tree.removeMember]; split
            · trivial
            · exact h
  | node _ _ _ ia ib =>
    rw [Tree.removeMember]
    split
    · exact h
    · exact blank (ia h.1) (ib h.2.1)
  | _ => exact h

theorem key (h : Levels issued t) (hp : t.key x = some p) : issued 0 p := by
  induction t with
  | leaf u q =>
    have eq : q = p := (by simpa [Tree.key] using hp : x = u ∧ q = p).2
    exact eq ▸ (show issued 0 q from h)
  | node a _ _ ia ib =>
    cases e : a.key x with
    | none => exact ib h.2.1 (by simpa [Tree.key, e] using hp)
    | some q => exact ia h.1 (by simpa [Tree.key, e] using hp)
  | _ => contradiction

theorem install (h : Levels issued t) (perfect : t.Perfect) (u : U)
    (path : PathLevels issued m) (len : m.layers.length = t.depth) :
    Levels issued (t.install u m) := by
  induction t generalizing m with
  | leaf =>
    rw [Tree.install]
    split
    · exact path.1
    · exact h
  | node a b _ ia ib =>
    rw [Tree.depth] at len
    have down : m.down.layers.length = a.depth := by simp [Patch.down, len]
    rw [Tree.install]
    split_ifs
    · exact h
    · exact ⟨h.1, ib h.2.1 perfect.2.1 path.down (down.trans perfect.2.2), path.top len⟩
    · exact ⟨ia h.1 perfect.1 path.down down, h.2.1, by rw [Tree.depth_install]; exact path.top len⟩
  | _ => exact h

theorem splice (h : Levels issued t) (u : U) (ds : List P.PK) (path : PathLevels issued m) :
    Levels issued (t.splice u m ds) := by
  induction t with
  | leaf =>
    rw [Tree.splice]
    split
    · exact path.1
    · exact h
  | node a b _ ia ib =>
    simp only [Tree.splice]
    split_ifs
    · exact h
    · exact mergeNode h.1 (ib h.2.1) h.2.2 ds (path.2 _)
    · refine mergeNode (ia h.1) h.2.1 ?_ ds ?_
      · rw [Tree.depth_splice]; exact h.2.2
      · rw [Tree.depth_splice]; exact path.2 _
  | _ => exact h

end Levels

end Proofs.BeeKEM.Security

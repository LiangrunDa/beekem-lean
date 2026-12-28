module

public import Proofs.BeeKEM.Update

@[expose] public section

namespace Proofs.BeeKEM.Tree

variable {U : Type} [DecidableEq U] {P : Suite} {t l r : Tree U P}

def Apart (a b : Tree U P) : Prop := ∀ x, a.key x = none ∨ b.key x = none

def Unique : Tree U P → Prop
  | .node a b _ => a.Unique ∧ b.Unique ∧ a.Apart b
  | _ => True

theorem unique_vacant (n : Nat) : (vacant (U := U) (P := P) n).Unique := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, ih, fun x ↦ .inl (key_vacant _ x)⟩

theorem unique_grow (ht : t.Unique) : t.grow.Unique := by
  unfold grow
  split
  · exact ht
  · exact ⟨ht, unique_vacant _, fun x ↦ .inr (key_vacant _ x)⟩

theorem none_children {vs : List (Version P)} {u : U} (h : (node l r vs).key u = none) :
    l.key u = none ∧ r.key u = none := by
  cases hl : l.key u <;> simp_all [key]

theorem unique_fill (ht : t.Unique) {u : U} (hu : t.key u = none) (p : P.PK) :
    (t.fill u p).Unique := by
  induction t with
  | node l r vs il ir =>
    obtain ⟨hl, hr⟩ := none_children hu
    rw [fill]
    split_ifs
    · refine ⟨ht.1, ir ht.2.1 hr, fun x ↦ ?_⟩
      by_cases h : x = u
      · exact .inl (h ▸ hl)
      · rw [key_fill_other _ _ h]
        exact ht.2.2 x
    · refine ⟨il ht.1 hl, ht.2.1, fun x ↦ ?_⟩
      by_cases h : x = u
      · exact .inr (h ▸ hr)
      · rw [key_fill_other _ _ h]
        exact ht.2.2 x
    · exact ht
  | _ => trivial

theorem unique_add (ht : t.Unique) {u : U} (hu : t.key u = none) (p : P.PK) :
    (t.addMember u p).Unique :=
  unique_grow (unique_fill (unique_grow ht) (by simpa using hu) p)

theorem unique_remove (ht : t.Unique) (u : U) : (t.removeMember u).Unique := by
  induction t with
  | leaf => rw [removeMember]; split <;> trivial
  | node l r w il ir =>
    rw [removeMember]
    split
    · exact ht
    · refine ⟨il ht.1, ir ht.2.1, fun x ↦ ?_⟩
      rw [key_remove, key_remove]
      split
      · exact .inl rfl
      · exact ht.2.2 x
  | _ => trivial

@[simp] theorem key_install_none (t : Tree U P) (u x : U) (m : Patch P) :
    (t.install u m).key x = none ↔ t.key x = none := by
  rw [key_install]
  split <;> simp_all

theorem unique_install (ht : t.Unique) (u : U) (m : Patch P) : (t.install u m).Unique := by
  induction t generalizing m with
  | leaf => rw [install]; split <;> trivial
  | node l r w il ir =>
    rw [install]
    split_ifs
    · exact ht
    · exact ⟨ht.1, ir ht.2.1 _, by simpa [Apart] using ht.2.2⟩
    · exact ⟨il ht.1 _, ht.2.1, by simpa [Apart] using ht.2.2⟩
  | _ => trivial

structure WellFormed (K : Keys P) (t : Tree U P) : Prop where
  valid : t.Valid K
  perfect : t.Perfect
  unique : t.Unique

variable {K : Keys P}

theorem wellFormed_create (x : U) (p : P.PK) : (createGroup x p).WellFormed K :=
  ⟨valid_blank (by trivial) (by trivial), by simp [createGroup, Perfect, depth],
    by simp [createGroup, Unique, Apart, key]⟩

theorem WellFormed.add (ht : t.WellFormed K) {x : U} (hx : t.key x = none) (p : P.PK) :
    (t.addMember x p).WellFormed K :=
  ⟨valid_add ht.valid _ _, perfect_add ht.perfect _ _, unique_add ht.unique hx _⟩

theorem WellFormed.remove (ht : t.WellFormed K) (x : U) :
    (t.removeMember x).WellFormed K :=
  ⟨valid_remove ht.valid x, perfect_remove ht.perfect x, unique_remove ht.unique x⟩

theorem WellFormed.rotate (ht : t.WellFormed K) {x : U} {τ : Tape P} (hx : t.Member x)
    (ok : (t.plan K x τ).Ok) : (t.update K x τ).WellFormed K :=
  ⟨valid_update ht.valid hx ok, perfect_install ht.perfect _ _, unique_install ht.unique _ _⟩

end Proofs.BeeKEM.Tree

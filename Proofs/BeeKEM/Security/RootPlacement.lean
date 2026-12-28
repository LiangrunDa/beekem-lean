module

public import Proofs.BeeKEM.Security.KeyGraph

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {P : Suite} {U : Type} {t l r : Tree U P} {p : P.PK} {w : List (Version P)}
  {group : P.PK → Prop} {m : Patch P}

namespace Stored

theorem nil_iff :
    Stored p (l.node r []) ↔ Stored p l ∨ Stored p r := by
  simp [Stored, Internal]

theorem vacant (d : Nat) : ¬ Stored p (Tree.vacant (U := U) d) := by
  induction d with
  | zero => exact id
  | succ _ ih => simp [Tree.vacant, nil_iff, ih]

theorem grow (h : Stored p t.grow) : Stored p t := by
  unfold Tree.grow at h
  split at h
  · exact h
  · exact (nil_iff.mp h).resolve_right (vacant _)

theorem fill {x : U} {a : P.PK} (h : Stored p (t.fill x a)) : Stored p t := by
  induction t with
  | node l r w il ir =>
    rw [Tree.fill] at h
    split_ifs at h
    · exact .inr ((nil_iff.mp h).imp_right ir)
    · exact .inr ((nil_iff.mp h).imp_left il)
    · exact h
  | _ => contradiction

variable [DecidableEq U] {x : U}

theorem remove (h : Stored p (t.removeMember x)) : Stored p t := by
  induction t with
  | node l r w il ir =>
    rw [Tree.removeMember] at h
    split at h
    · exact h
    · exact .inr ((nil_iff.mp h).imp il ir)
  | leaf => rw [Tree.removeMember] at h; split at h <;> contradiction
  | _ => contradiction

theorem install (h : Stored p (t.install x m)) : Stored p t ∨ Internal m.layers p := by
  induction t generalizing m with
  | node l r w il ir =>
    have old (hs : Stored p l ∨ Stored p r) : Stored p (l.node r w) := .inr hs
    have up (hs : Internal m.down.layers p) : Internal m.layers p := by
      obtain ⟨v, hv, he⟩ := hs
      exact ⟨v, List.mem_of_mem_tail hv, he⟩
    have top (hs : Internal (m.layers.take 1) p) : Internal m.layers p := by
      obtain ⟨v, hv, he⟩ := hs
      exact ⟨v, List.mem_of_mem_take hv, he⟩
    rw [Tree.install] at h
    split_ifs at h
    · exact .inl h
    · rcases h with h | h | h
      · exact .inr (top h)
      · exact .inl (old (.inl h))
      · exact (ir h).imp (fun e ↦ old (.inr e)) up
    · rcases h with h | h | h
      · exact .inr (top h)
      · exact (il h).imp (fun e ↦ old (.inl e)) up
      · exact .inl (old (.inr h))
  | leaf => rw [Tree.install] at h; split at h <;> contradiction
  | _ => contradiction

end Stored

namespace NoRootBelow

theorem of_absent (h : ∀ p, group p → ¬ Stored p t) : NoRootBelow group t := by
  cases t with
  | node l r w =>
    exact fun p hp ↦ not_or.mp (fun hs ↦ h p hp (.inr hs))
  | _ => trivial

theorem create (u : U) (q : P.PK) : NoRootBelow group (Tree.createGroup u q) :=
  fun _ _ ↦ ⟨id, id⟩

theorem add (h : NoRootBelow group t) (space : t.space = true) (u : U) (q : P.PK) :
    NoRootBelow group (t.addMember u q) := by
  apply of_absent
  intro p hp hs
  have e : t.grow = t := by simp [Tree.grow, space]
  rw [Tree.addMember, e] at hs
  have hf := hs.grow
  cases t with
  | node l r w =>
    rw [Tree.space, Bool.or_eq_true] at space
    have no := h p hp
    rw [Tree.fill] at hf
    split_ifs at hf with a b
    · exact (Stored.nil_iff.mp hf).elim no.1 (fun h ↦ no.2 h.fill)
    · exact (Stored.nil_iff.mp hf).elim (fun h ↦ no.1 h.fill) no.2
    · exact space.elim b a
  | _ => contradiction

variable [DecidableEq U]

theorem remove (h : NoRootBelow group t) (u : U) : NoRootBelow group (t.removeMember u) := by
  cases t with
  | node l r w =>
    rw [Tree.removeMember]
    split
    · exact h
    · exact fun p hp ↦ ⟨fun hs ↦ (h p hp).1 hs.remove, fun hs ↦ (h p hp).2 hs.remove⟩
  | leaf => rw [Tree.removeMember]; split <;> trivial
  | _ => trivial

theorem install (h : NoRootBelow group t)
    (fresh : ∀ v ∈ m.layers.tail, ¬ group v.pk) (u : U) :
    NoRootBelow group (t.install u m) := by
  have bound {a : Tree U P} {q : P.PK} (hq : group q) (no : ¬ Stored q a) :
      ¬ Stored q (a.install u m.down) := by
    intro hs
    obtain ⟨v, hv, rfl⟩ := hs.install.resolve_left no
    exact fresh v hv hq
  cases t with
  | node l r w =>
    rw [Tree.install]
    split_ifs
    · exact h
    · exact fun p hp ↦ ⟨(h p hp).1, bound hp (h p hp).2⟩
    · exact fun p hp ↦ ⟨bound hp (h p hp).1, (h p hp).2⟩
  | leaf => rw [Tree.install]; split <;> trivial
  | _ => trivial

theorem next {K : Keys P} {a : Action U P} (h : NoRootBelow group t)
    (space : t.space = true) (fresh : ∀ v ∈ (a.send K t).versions.tail, ¬ group v.pk) :
    NoRootBelow group (a.next K t) := by
  cases a with
  | add => exact h.add space _ _
  | remove => exact h.remove _
  | update => exact h.install fresh _

end NoRootBelow

end Proofs.BeeKEM.Security

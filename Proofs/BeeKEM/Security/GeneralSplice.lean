module

public import Proofs.BeeKEM.Security.GeneralResolution

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {t b l r a d : Tree U P} {w : List (Version P)}
  {m : Patch P} {ds : List P.PK} {v : Version P} {N : Network U P}
  {ops : Nat → Action U P} {all : View}

inductive Seating (U : Type)
  | openSlot
  | member (x : U)
  | node (l r : Seating U)

def seats : Tree U P → Seating U
  | .empty | .tomb _ => .openSlot
  | .leaf x _ => .member x
  | .node l r _ => .node (seats l) (seats r)

namespace Seating

def Keeps : Seating U → Seating U → Prop
  | .openSlot, .openSlot | .openSlot, .member _ => True
  | .member x, .member y => x = y
  | .node l r, .node a b => l.Keeps a ∧ r.Keeps b
  | _, _ => False

theorem Keeps.refl (s : Seating U) : s.Keeps s := by
  induction s with
  | node _ _ il ir => exact ⟨il, ir⟩
  | _ => simp [Keeps]

theorem Keeps.of_eq {s v : Seating U} (h : s = v) : s.Keeps v := h ▸ refl _

theorem Keeps.trans {s v z : Seating U} (h : s.Keeps v) (g : v.Keeps z) : s.Keeps z := by
  induction s generalizing v z with
  | node _ _ il ir =>
    cases v <;> cases z <;> simp only [Keeps] at h g ⊢
    exact ⟨il h.1 g.1, ir h.2 g.2⟩
  | _ => cases v <;> cases z <;> simp_all [Keeps]

theorem Keeps.depth (h : (seats b).Keeps (seats t)) : b.depth = t.depth := by
  induction b generalizing t with
  | node _ _ _ il _ =>
    cases t <;> simp only [seats, Keeps] at h
    exact congrArg Nat.succ (il h.1)
  | _ => cases t <;> simp_all [seats, Keeps, Tree.depth]

end Seating

theorem seats_mergeNode (l r : Tree U P) (old : List (Version P)) (ds : List P.PK)
    (new : Option (Version P)) :
    seats (Tree.mergeNode l r old ds new) = .node (seats l) (seats r) := by
  obtain ⟨z, he⟩ := Tree.mergeNode_shape l r old ds new
  rw [he, seats]

variable [DecidableEq U] {u : U}

theorem Seating.Keeps.member (h : (seats b).Keeps (seats t)) :
    ∀ x, b.Member x → t.Member x := by
  intro x hx
  induction b generalizing t with
  | node a d z ia id =>
    cases t <;> simp only [seats, Seating.Keeps] at h
    rename_i l r w
    obtain ⟨p, hp⟩ := hx
    by_cases ha : a.key x = none
    · obtain ⟨q, hq⟩ := id h.2 ⟨p, by simpa [Tree.key, ha] using hp⟩
      cases hl : l.key x with
      | none => exact ⟨q, by simp [Tree.key, hl, hq]⟩
      | some k => exact ⟨k, by simp [Tree.key, hl]⟩
    · obtain ⟨q, hq⟩ := ia h.1 (Option.ne_none_iff_exists'.mp ha)
      exact ⟨q, by simp [Tree.key, hq]⟩
  | leaf => cases t <;> simp_all [seats, Seating.Keeps, Tree.Member, Tree.key]
  | _ => obtain ⟨_, he⟩ := hx; contradiction

@[simp] theorem seats_splice (t : Tree U P) (u : U) (m : Patch P) (ds : List P.PK) :
    seats (t.splice u m ds) = seats t := by
  induction t with
  | leaf => rw [Tree.splice]; split <;> rfl
  | node a b w ia ib =>
    simp only [Tree.splice]
    split_ifs <;> simp only [seats_mergeNode, seats, ia, ib]
  | _ => rfl

@[simp] theorem seats_install (t : Tree U P) (u : U) (m : Patch P) :
    seats (t.install u m) = seats t := by
  induction t generalizing m with
  | leaf => rw [Tree.install]; split <;> rfl
  | node a b w ia ib =>
    rw [Tree.install]
    split_ifs <;> simp only [seats, ia, ib]
  | _ => rfl

theorem Indexed.merge_children {new : Option (Version P)}
    (h : Indexed N all (Tree.mergeNode l r w ds new)) : Indexed N all l ∧ Indexed N all r := by
  obtain ⟨z, he⟩ := Tree.mergeNode_shape l r w ds new
  rw [he] at h
  exact ⟨h.left, h.right⟩

theorem Certified.merge_from_of_separated (fresh : SeparatedKeys N ops all)
    (src : Indexed N all (.node a d [v]))
    (cert : Certified (Registered N all) (broadcasts N all) (.node a d [v]))
    (dst : Indexed N all (Tree.mergeNode l r w ds (some v)))
    (keep : ∀ x, (a.node d []).Member x → (l.node r []).Member x)
    (hl : Certified (Registered N all) (broadcasts N all) l)
    (hr : Certified (Registered N all) (broadcasts N all) r) :
    Certified (Registered N all) (broadcasts N all) (Tree.mergeNode l r w ds (some v)) := by
  simp only [Tree.mergeNode] at dst ⊢
  split
  · split
    · rename_i eq cover
      simp only [eq, cover, ↓reduceIte] at dst
      obtain ⟨hv, rev⟩ := cert.2.2 v rfl
      have incl (p) (hp : p ∈ (l.node r []).resolve) : p ∈ (a.node d []).resolve :=
        rev p ((dst.covered.2.2 v rfl).2.2 p hp) (dst.blank.source hp)
      have back := src.blank.reverse_subset_of_separated dst.blank fresh (blank cert.1 cert.2.1) keep incl
      refine ⟨hl, hr, ?_⟩
      intro z hz
      cases hz
      exact ⟨hv, fun p hp hi ↦ back p (rev p hp hi)⟩
    · exact blank hl hr
  · exact ⟨hl, hr, by simp⟩

theorem Certified.merge_from (fresh : Fresh N ops all)
    (src : Indexed N all (.node a d [v]))
    (cert : Certified (Registered N all) (broadcasts N all) (.node a d [v]))
    (dst : Indexed N all (Tree.mergeNode l r w ds (some v)))
    (keep : ∀ x, (a.node d []).Member x → (l.node r []).Member x)
    (hl : Certified (Registered N all) (broadcasts N all) l)
    (hr : Certified (Registered N all) (broadcasts N all) r) :
    Certified (Registered N all) (broadcasts N all) (Tree.mergeNode l r w ds (some v)) :=
  Certified.merge_from_of_separated fresh.separated src cert dst keep hl hr

private theorem rev_at (v : Version P) (w : List (Version P)) {n : Nat} (h : w.length = n) :
    (v :: w).reverse[n]? = some v := by
  rw [← h, List.reverse_cons, List.getElem?_append_right (by simp)]
  simp

theorem Certified.splice_from_of_separated (fresh : SeparatedKeys N ops all)
    (h : Certified (Registered N all) (broadcasts N all) t)
    (src : Indexed N all (b.install u m))
    (cert : Certified (Registered N all) (broadcasts N all) (b.install u m))
    (dst : Indexed N all (t.splice u m ds)) (keep : (seats b).Keeps (seats t))
    (pf : b.Perfect) (pt : t.Perfect) (uniq : t.Unique) (mem : b.Member u)
    (len : m.layers.length = b.depth) :
    Certified (Registered N all) (broadcasts N all) (t.splice u m ds) := by
  induction b generalizing t m with
  | empty | tomb => obtain ⟨_, he⟩ := mem; contradiction
  | leaf x k =>
    cases t <;> simp only [seats, Seating.Keeps] at keep
    rw [Tree.splice] at dst ⊢
    split
    · rename_i eq
      simp only [eq, ↓reduceIte] at dst
      exact ⟨u, dst.owner u _ (by simp [Tree.key, eq])⟩
    · exact h
  | node a d z ia id =>
    cases t <;> simp only [seats, Seating.Keeps] at keep
    rename_i l r w
    obtain ⟨q, _ | ⟨v, tail⟩⟩ := m
    · contradiction
    change tail.length + 1 = a.depth + 1 at len
    have la := Nat.succ.inj len
    have ll := la.trans keep.1.depth
    let sub : Patch P := ⟨q, tail⟩
    obtain ⟨p, hp⟩ := mem
    cases ha : a.key u with
    | some y =>
      have hu : a.Member u := ⟨y, ha⟩
      obtain ⟨k, hk⟩ := keep.1.member u hu
      simp only [Tree.install, ha, reduceCtorEq, ↓reduceIte, Patch.down, List.tail_cons,
        List.take_succ_cons, List.take_zero] at src cert
      simp only [Tree.splice, hk, reduceCtorEq, ↓reduceIte, rev_at v tail ll] at dst ⊢
      rw [Tree.splice_cons pt.1 v (m := sub) (Nat.le_of_eq ll.symm)] at dst ⊢
      have child := ia h.1 src.left cert.1 dst.merge_children.1 keep.1 pf.1 pt.1 uniq.1 hu la
      refine merge_from_of_separated fresh src cert dst ?_ child h.2.1
      apply Seating.Keeps.member
      simpa only [seats, seats_install, seats_splice, Seating.Keeps] using keep
    | none =>
      have hu : d.Member u := ⟨p, by simpa [Tree.key, ha] using hp⟩
      obtain ⟨k, hk⟩ := keep.2.member u hu
      have hl := (uniq.2.2 u).resolve_right (by simp [hk])
      simp only [Tree.install, ha, show d.key u = some p by simpa [Tree.key, ha] using hp,
        reduceCtorEq, ↓reduceIte, Patch.down, List.tail_cons, List.take_succ_cons,
        List.take_zero] at src cert
      simp only [Tree.splice, hl, hk, reduceCtorEq, ↓reduceIte, rev_at v tail ll] at dst ⊢
      rw [Tree.splice_cons pt.2.1 v (m := sub) (Nat.le_of_eq (ll.trans pt.2.2).symm)] at dst ⊢
      have child := id h.2.1 src.right cert.2.1 dst.merge_children.2 keep.2 pf.2.1 pt.2.1
        uniq.2.1 hu (la.trans pf.2.2)
      refine merge_from_of_separated fresh src cert dst ?_ h.1 child
      apply Seating.Keeps.member
      simpa only [seats, seats_install, seats_splice, Seating.Keeps] using keep

theorem Certified.splice_from (fresh : Fresh N ops all)
    (h : Certified (Registered N all) (broadcasts N all) t)
    (src : Indexed N all (b.install u m))
    (cert : Certified (Registered N all) (broadcasts N all) (b.install u m))
    (dst : Indexed N all (t.splice u m ds)) (keep : (seats b).Keeps (seats t))
    (pf : b.Perfect) (pt : t.Perfect) (uniq : t.Unique) (mem : b.Member u)
    (len : m.layers.length = b.depth) :
    Certified (Registered N all) (broadcasts N all) (t.splice u m ds) :=
  Certified.splice_from_of_separated fresh.separated h src cert dst keep pf pt uniq mem len

end Proofs.BeeKEM.Security

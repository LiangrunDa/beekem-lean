module

public import Proofs.BeeKEM.Security.GeneralAccount

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P}
  {all : View} {t b : Tree U P} {x u : U} {M R : Finset U} {k : P.PK}
  {m : Patch P} {ds : List P.PK}

def projectOut (R : Finset U) : Tree U P → Tree U P
  | .leaf x p => if x ∈ R then .tomb x else .leaf x p
  | .node a b _ => .node (projectOut R a) (projectOut R b) []
  | t => t

namespace projectOut

@[simp] theorem depth (R : Finset U) (t : Tree U P) : (projectOut R t).depth = t.depth := by
  induction t with
  | leaf => rw [projectOut]; split <;> rfl
  | _ => simp_all [projectOut, Tree.depth]

@[simp] theorem space (R : Finset U) (t : Tree U P) : (projectOut R t).space = t.space := by
  induction t with
  | leaf => rw [projectOut]; split <;> rfl
  | _ => simp_all [projectOut, Tree.space]

@[simp] theorem key (R : Finset U) (t : Tree U P) (x : U) :
    (projectOut R t).key x = if x ∈ R then none else t.key x := by
  induction t with
  | leaf y p =>
    by_cases h : x = y
    · subst y
      by_cases hx : x ∈ R <;> simp [projectOut, Tree.key, hx]
    · rw [projectOut]; split <;> simp [Tree.key, h]
  | node a b w ia ib =>
    by_cases hx : x ∈ R <;> simp [projectOut, Tree.key, ia, ib, hx]
  | _ => simp [projectOut, Tree.key]

@[simp] theorem slots_eq (R M : Finset U) (k : P.PK) (t : Tree U P) :
    slots M k (projectOut R t) = retiredSlots M R k t := by
  induction t with
  | leaf => rw [projectOut, retiredSlots]; split <;> rfl
  | _ => simp_all [projectOut, slots, retiredSlots]

theorem member (out : x ∉ R) (mem : t.Member x) : (projectOut R t).Member x := by
  simpa only [Tree.Member, key, out, ↓reduceIte] using mem

end projectOut

namespace Account

private theorem preserve (fill : Fills (slots M k (projectOut R b)) (slots M k t))
    (safe : x ∈ R → b.key x = none) (clean : marked M t = false) (hx : b.Member x) :
    t.Member x := by
  have out : x ∉ R := by
    intro hr
    obtain ⟨p, hp⟩ := hx
    simp [safe hr] at hp
  exact (Seating.Keeps.of_eq (fill.clear clean).1).member x (projectOut.member out hx)

theorem splice_fills (h : Account N all x (sweep M t))
    (src : Account N all x (b.install u m)) (dst : Indexed N all (t.splice u m ds))
    (fill : Fills (slots M k (projectOut R b)) (slots M k t))
    (safe : x ∈ R → b.key x = none) (old : u ∉ M) (live : u ∉ R)
    (pf : b.Perfect) (pt : t.Perfect) (uniq : t.Unique) (mem : b.Member u)
    (len : m.layers.length = b.depth) :
    Account N all x (sweep M (t.splice u m ds)) := by
  induction b generalizing t m with
  | empty | tomb => obtain ⟨_, he⟩ := mem; contradiction
  | leaf y p =>
    obtain ⟨z, hz⟩ := mem
    rw [Tree.key] at hz
    have hy : y = u := by split at hz <;> simp_all
    subst y
    simp only [projectOut, live, ↓reduceIte] at fill
    cases t <;> simp only [slots, Fills] at fill
    rw [Tree.splice]; split <;> trivial
  | node a d z ia id =>
    have keeps := preserve fill safe
    rw [projectOut] at fill
    cases t <;> simp only [slots, Fills] at fill
    rename_i l r w
    obtain ⟨q, _ | ⟨v, tail⟩⟩ := m
    · contradiction
    change tail.length + 1 = a.depth + 1 at len
    have la := Nat.succ.inj len
    have ll : tail.length = l.depth := la.trans (by simpa using fill.1.depth)
    have rev : (v :: tail).reverse[l.depth]? = some v := by
      rw [← ll, List.reverse_cons, List.getElem?_append_right (by simp)]
      simp
    let sub : Patch P := ⟨q, tail⟩
    obtain ⟨p, hp⟩ := mem
    cases ha : a.key u with
    | some y =>
      have hu : a.Member u := ⟨y, ha⟩
      obtain ⟨z, hz⟩ := Fills.old (b := projectOut R a) (t := l)
        fill.1 old (projectOut.member live hu)
      simp only [Tree.install, ha, reduceCtorEq, ↓reduceIte, Patch.down, List.tail_cons,
        List.take_succ_cons, List.take_zero] at src
      simp only [Tree.splice, hz, rev, reduceCtorEq, ↓reduceIte] at dst ⊢
      rw [Tree.splice_cons pt.1 v (m := sub) (Nat.le_of_eq ll.symm)] at dst ⊢
      have child := ia h.1 src.1 dst.merge_children.1 fill.1
        (fun he ↦ (Tree.none_children (safe he)).1) pf.1 pt.1 uniq.1 hu la
      apply merge src dst child h.2.1
      simpa only [marked, marked.splice, Tree.Member, ← Option.ne_none_iff_exists', Tree.key,
        Ne, Option.or_eq_none_iff, Tree.key_install_none, Tree.key_splice_none] using keeps
    | none =>
      have hu : d.Member u := ⟨p, by simpa [Tree.key, ha] using hp⟩
      obtain ⟨z, hz⟩ := Fills.old (b := projectOut R d) (t := r)
        fill.2 old (projectOut.member live hu)
      have hl := (uniq.2.2 u).resolve_right (by simp [hz])
      simp only [Tree.install, ha, show d.key u = some p by simpa [Tree.key, ha] using hp,
        reduceCtorEq, ↓reduceIte, Patch.down, List.tail_cons, List.take_succ_cons,
        List.take_zero] at src
      simp only [Tree.splice, hl, hz, rev, reduceCtorEq, ↓reduceIte] at dst ⊢
      rw [Tree.splice_cons pt.2.1 v (m := sub) (Nat.le_of_eq (ll.trans pt.2.2).symm)] at dst ⊢
      have child := id h.2.1 src.2.1 dst.merge_children.2 fill.2
        (fun he ↦ (Tree.none_children (safe he)).2) pf.2.1 pt.2.1 uniq.2.1 hu (la.trans pf.2.2)
      apply merge src dst h.1 child
      simpa only [marked, marked.splice, Tree.Member, ← Option.ne_none_iff_exists', Tree.key,
        Ne, Option.or_eq_none_iff, Tree.key_install_none, Tree.key_splice_none] using keeps

theorem splice_expansion (h : Account N all x (sweep M t))
    (src : Account N all x (b.install u m)) (dst : Indexed N all (t.splice u m ds))
    (exp : Expansion (slots M k (projectOut R b)) (slots M k t))
    (safe : x ∈ R → b.key x = none) (old : u ∉ M) (live : u ∉ R)
    (pf : b.Perfect) (space : b.space = true) (pt : t.Perfect) (uniq : t.Unique)
    (mem : b.Member u) (len : m.layers.length = b.depth) :
    Account N all x (sweep M (t.splice u m ds)) := by
  induction t with
  | node l r w il _ =>
    rw [slots] at exp
    cases exp with
    | same fill => exact h.splice_fills src dst fill safe old live pf pt uniq mem len
    | larger left full =>
      have active := Expansion.old (b := projectOut R b) (t := l) left old
        (projectOut.member live mem)
      obtain ⟨p, hp⟩ := active
      have dirty := Expansion.full (b := projectOut R b) (t := l) left
        (by simpa using space) (by simpa using full)
      have mark : marked M (l.splice u m ds) = true := by simpa only [marked.splice] using dirty
      simp only [Tree.splice, hp, reduceCtorEq, ↓reduceIte] at dst ⊢
      have child := il h.1 dst.merge_children.1 left pt.1 uniq.1
      have touched : (marked M (l.splice u m ds) || marked M r) = true := by simp [mark]
      rw [sweep.merge_dirty touched]
      exact blank child h.2.1
  | _ =>
    cases exp with
    | same fill => exact h.splice_fills src dst fill safe old live pf pt uniq mem len

end Account
end Proofs.BeeKEM.Security

module

public import Proofs.BeeKEM.Security.GeneralGrowth

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {t b : Tree U P} {M : Finset U} {k : P.PK}
  {u : U} {m : Patch P} {ds : List P.PK} {N : Network U P} {all : View}
  {ops : Nat → Action U P}

theorem Certified.splice_fills_of_separated (fresh : SeparatedKeys N ops all)
    (h : Certified (Registered N all) (broadcasts N all) (sweep M t))
    (src : Indexed N all (b.install u m))
    (cert : Certified (Registered N all) (broadcasts N all) (b.install u m))
    (dst : Indexed N all (t.splice u m ds)) (fill : Fills (slots M k b) (slots M k t))
    (old : u ∉ M) (pf : b.Perfect) (pt : t.Perfect) (uniq : t.Unique) (mem : b.Member u)
    (len : m.layers.length = b.depth) :
    Certified (Registered N all) (broadcasts N all) (sweep M (t.splice u m ds)) := by
  induction b generalizing t m with
  | empty | tomb => obtain ⟨_, he⟩ := mem; contradiction
  | leaf =>
    cases t <;> simp only [slots, Fills] at fill
    rw [Tree.splice] at dst ⊢
    split
    · rename_i eq
      simp only [eq, ↓reduceIte] at dst
      exact ⟨u, dst.owner u _ (by simp [Tree.key, eq])⟩
    · exact h
  | node a d z ia id =>
    by_cases clear : marked M t = false
    · have same := (fill.clear clear).1
      rw [sweep.of_clear clear] at h
      rw [sweep.of_clear (by simpa only [marked.splice] using clear)]
      exact h.splice_from_of_separated fresh src cert dst (.of_eq same) pf pt uniq mem len
    cases t <;> simp only [slots, Fills] at fill
    rename_i l r w
    have dirty : (marked M l || marked M r) = true := Bool.eq_true_of_not_eq_false clear
    obtain ⟨q, _ | ⟨v, tail⟩⟩ := m
    · contradiction
    change tail.length + 1 = a.depth + 1 at len
    have la := Nat.succ.inj len
    have ll : tail.length = l.depth := la.trans (by simpa using fill.1.depth)
    let sub : Patch P := ⟨q, tail⟩
    obtain ⟨p, hp⟩ := mem
    cases ha : a.key u with
    | some y =>
      have hu : a.Member u := ⟨y, ha⟩
      obtain ⟨z, hz⟩ := Fills.old (b := a) (t := l) fill.1 old hu
      simp only [Tree.install, ha, reduceCtorEq, ↓reduceIte, Patch.down, List.tail_cons,
        List.take_succ_cons, List.take_zero] at src cert
      simp only [Tree.splice, hz, reduceCtorEq, ↓reduceIte] at dst ⊢
      rw [Tree.splice_cons pt.1 v (m := sub) (Nat.le_of_eq ll.symm)] at dst ⊢
      have child := ia h.1 src.left cert.1 dst.merge_children.1 fill.1 pf.1 pt.1 uniq.1 hu la
      rw [sweep.merge_dirty (by simpa only [marked.splice] using dirty)]
      exact blank child h.2.1
    | none =>
      have hu : d.Member u := ⟨p, by simpa [Tree.key, ha] using hp⟩
      obtain ⟨z, hz⟩ := Fills.old (b := d) (t := r) fill.2 old hu
      have hl := (uniq.2.2 u).resolve_right (by simp [hz])
      simp only [Tree.install, ha, show d.key u = some p by simpa [Tree.key, ha] using hp,
        reduceCtorEq, ↓reduceIte, Patch.down, List.tail_cons, List.take_succ_cons,
        List.take_zero] at src cert
      simp only [Tree.splice, hl, hz, reduceCtorEq, ↓reduceIte] at dst ⊢
      rw [Tree.splice_cons pt.2.1 v (m := sub) (Nat.le_of_eq (ll.trans pt.2.2).symm)] at dst ⊢
      have child := id h.2.1 src.right cert.2.1 dst.merge_children.2 fill.2 pf.2.1 pt.2.1
        uniq.2.1 hu (la.trans pf.2.2)
      rw [sweep.merge_dirty (by simpa only [marked.splice] using dirty)]
      exact blank h.1 child

theorem Certified.splice_fills (fresh : Fresh N ops all)
    (h : Certified (Registered N all) (broadcasts N all) (sweep M t))
    (src : Indexed N all (b.install u m))
    (cert : Certified (Registered N all) (broadcasts N all) (b.install u m))
    (dst : Indexed N all (t.splice u m ds)) (fill : Fills (slots M k b) (slots M k t))
    (old : u ∉ M) (pf : b.Perfect) (pt : t.Perfect) (uniq : t.Unique) (mem : b.Member u)
    (len : m.layers.length = b.depth) :
    Certified (Registered N all) (broadcasts N all) (sweep M (t.splice u m ds)) :=
  Certified.splice_fills_of_separated fresh.separated h src cert dst fill old pf pt uniq mem len

theorem NoRootBelow.marked_absent {group : P.PK → Prop} (h : NoRootBelow group (Security.sweep M t))
    (dirty : marked M t = true) (p : P.PK) (hp : group p) : ¬ Stored p (Security.sweep M t) := by
  cases t with
  | node =>
    rw [Security.sweep.of_marked dirty] at h ⊢
    rw [Stored.nil_iff]
    exact not_or.mpr (h p hp)
  | _ => exact id

theorem Checked.splice_fills_of_separated (h : Checked N all (sweep M t)) (fresh : SeparatedKeys N ops all)
    (src : Indexed N all (b.install u m))
    (cert : Certified (Registered N all) (broadcasts N all) (b.install u m))
    (dst : Indexed N all (t.splice u m ds)) (fill : Fills (slots M k b) (slots M k t))
    (old : u ∉ M) (pf : b.Perfect) (pt : t.Perfect) (uniq : t.Unique) (mem : b.Member u)
    (len : m.layers.length = b.depth) (tail : ∀ v ∈ m.layers.tail, ¬ IsGroup N all v.pk) :
    Checked N all (sweep M (t.splice u m ds)) := by
  refine ⟨sweep.unique dst.unique _,
    h.origins.splice_fills_of_separated fresh src cert dst fill old pf pt uniq mem len, ?_⟩
  have length : m.layers.length = (sweep M t).depth := by
    rw [sweep.depth, len]
    simpa using fill.depth
  rw [← sweep.splice_twice]
  exact (h.roots.splice (sweep.perfect pt _) length tail _ _).sweep _

theorem Checked.splice_fills (h : Checked N all (sweep M t)) (fresh : Fresh N ops all)
    (src : Indexed N all (b.install u m))
    (cert : Certified (Registered N all) (broadcasts N all) (b.install u m))
    (dst : Indexed N all (t.splice u m ds)) (fill : Fills (slots M k b) (slots M k t))
    (old : u ∉ M) (pf : b.Perfect) (pt : t.Perfect) (uniq : t.Unique) (mem : b.Member u)
    (len : m.layers.length = b.depth) (tail : ∀ v ∈ m.layers.tail, ¬ IsGroup N all v.pk) :
    Checked N all (sweep M (t.splice u m ds)) :=
  Checked.splice_fills_of_separated h fresh.separated src cert dst fill old pf pt uniq mem len tail

theorem Checked.splice_expansion_of_separated (h : Checked N all (sweep M t)) (fresh : SeparatedKeys N ops all)
    (src : Indexed N all (b.install u m))
    (cert : Certified (Registered N all) (broadcasts N all) (b.install u m))
    (dst : Indexed N all (t.splice u m ds)) (exp : Expansion (slots M k b) (slots M k t))
    (old : u ∉ M) (pf : b.Perfect) (space : b.space = true) (pt : t.Perfect)
    (uniq : t.Unique) (mem : b.Member u) (len : m.layers.length = b.depth)
    (tail : ∀ v ∈ m.layers.tail, ¬ IsGroup N all v.pk) :
    Checked N all (sweep M (t.splice u m ds)) := by
  induction t with
  | node l r w il _ =>
    have same := h.splice_fills_of_separated (k := k) fresh src cert dst
    rw [slots] at exp
    cases exp with
    | same fill => exact same fill old pf pt uniq mem len tail
    | larger left full =>
      have live := Expansion.old (b := b) (t := l) left old mem
      obtain ⟨p, hp⟩ := live
      have dirty := Expansion.full (b := b) (t := l) left space (by simpa using full)
      have mark : marked M (l.splice u m ds) = true := by simpa only [marked.splice] using dirty
      have chk : Checked N all (sweep M l) := ⟨h.unique.1, h.origins.1,
        NoRootBelow.of_absent (fun p hg ↦ (h.roots p hg).1)⟩
      have un := sweep.unique dst.unique M
      simp only [Tree.splice, hp, reduceCtorEq, ↓reduceIte] at dst un ⊢
      have child := il chk dst.merge_children.1 left pt.1 uniq.1
      have touched : (marked M (l.splice u m ds) || marked M r) = true := by simp [mark]
      rw [sweep.merge_dirty touched] at un ⊢
      exact ⟨un, Certified.blank child.origins h.origins.2.1,
        fun q hg ↦ ⟨child.roots.marked_absent mark q hg, (h.roots q hg).2⟩⟩
  | _ =>
    cases exp with
    | same fill => exact h.splice_fills_of_separated fresh src cert dst fill old pf pt uniq mem len tail

theorem Checked.splice_expansion (h : Checked N all (sweep M t)) (fresh : Fresh N ops all)
    (src : Indexed N all (b.install u m))
    (cert : Certified (Registered N all) (broadcasts N all) (b.install u m))
    (dst : Indexed N all (t.splice u m ds)) (exp : Expansion (slots M k b) (slots M k t))
    (old : u ∉ M) (pf : b.Perfect) (space : b.space = true) (pt : t.Perfect)
    (uniq : t.Unique) (mem : b.Member u) (len : m.layers.length = b.depth)
    (tail : ∀ v ∈ m.layers.tail, ¬ IsGroup N all v.pk) :
    Checked N all (sweep M (t.splice u m ds)) :=
  Checked.splice_expansion_of_separated h fresh.separated src cert dst exp old pf space pt uniq mem len tail

end Proofs.BeeKEM.Security

module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryTrie

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Tree

variable {t s l r : Tree} {lo i j d c : Nat} {x e p : Entry}

def splitAt (x : Entry) (d : Nat) (t : Tree) : Tree :=
  if bit x.key d then .fork x d t (.tip x) else .fork x d (.tip x) t

def place (x : Entry) (d : Nat) : Tree → Tree × Nat
  | .tip e => (splitAt x d (.tip e),1)
  | .fork p i l r =>
    if i < d then
      if bit x.key i then
        let out := place x d r
        (.fork p i l out.1,out.2+1)
      else
        let out := place x d l
        (.fork p i out.1 r,out.2+1)
    else (splitAt x d (.fork p i l r),1)

inductive Graft (x : Entry) (d : Nat) : Tree → Tree → Nat → Prop
  | here (old : Tree) : Graft x d old (splitAt x d old) 1
  | left {p i l l' r n} (child : Graft x d l l' n) :
      Graft x d (.fork p i l r) (.fork p i l' r) (n+1)
  | right {p i l r r' n} (child : Graft x d r r' n) :
      Graft x d (.fork p i l r) (.fork p i l r') (n+1)

theorem place_graft (x : Entry) (d : Nat) (t : Tree) :
    Graft x d t (place x d t).1 (place x d t).2 := by
  induction t with
  | tip => exact .here _
  | fork p i l r hl hr =>
    rw [place]
    split
    · split
      · exact .right hr
      exact .left hl
    exact .here _

theorem Graft.mem (g : Graft x d t s c) (y : Entry) : s.Has y ↔ y = x ∨ t.Has y := by
  induction g with
  | here =>
    unfold splitAt
    split
    · rw [Has, Has, or_comm]
    · rfl
  | left _ ih | right _ ih => simp only [Has,ih]; tauto

theorem Graft.space (g : Graft x d t s c) :
    s.leaves = t.leaves + 1 ∧ s.branches = t.branches + 1 ∧ s.bits = t.bits + x.key.size := by
  induction g with
  | here =>
    unfold splitAt
    split <;> simp [leaves,branches,bits,Nat.add_comm]
  | left _ ih | right _ ih => simp only [leaves,branches,bits]; omega

theorem Graft.kept (g : Graft x d t s c) (m : t.Has e) : s.Has e := (g.mem _).mpr (.inr m)

theorem place_cost (h : Good lo t) (x : Entry) (le : lo ≤ d) :
    (place x d t).2 + lo ≤ d + 1 := by
  induction h with
  | tip => simp only [place]; omega
  | fork base _ _ _ _ _ ihl ihr =>
    rw [place]
    split
    · rename_i lt
      have lc := ihl lt
      have rc := ihr lt
      split <;> dsimp only <;> omega
    dsimp only
    omega

theorem split_valid (h : Good (d+1) t) (base : lo ≤ d) (mem : t.Has e)
    (diff : Diff x.key e.key d) : Good lo (splitAt x d t) := by
  have old : Side x d (!bit x.key d) t := by
    intro y hy
    obtain ⟨same, now⟩ := h.earlier (Nat.lt_succ_self d) hy mem
    exact ⟨same.trans diff.before.symm, now.trans (Bool.eq_not_of_ne diff.apart.symm)⟩
  have new : Side x d (bit x.key d) (.tip x) := by
    intro y hy
    have eq : y = x := hy
    subst y
    exact ⟨fun _ _ ↦ rfl,rfl⟩
  have leaf : Good (d+1) (.tip x) := .tip diff.left
  cases key : bit x.key d <;> simp only [splitAt,key,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true] at new old ⊢
  · exact .fork base (.inl rfl) new old leaf h
  exact .fork base (.inr rfl) old new h leaf

theorem Graft.side {b : Bool} (g : Graft x d t s c) (lt : i < d)
    (old : Side p i b t) (mem : t.Has e) (diff : Diff x.key e.key d) :
    Side p i b s := by
  intro y hy
  rcases (g.mem y).mp hy with rfl | present
  · obtain ⟨same, atBit⟩ := old _ mem
    exact ⟨(diff.before.mono lt.le).trans same, (diff.before _ lt).trans atBit⟩
  exact old _ present

theorem place_valid (h : Good lo t) (base : lo ≤ d)
    (diff : Diff x.key (candidate x.key t).1.key d) :
    Good lo (place x d t).1 := by
  induction h with
  | tip =>
    have room : d < span _ := diff.right
    exact split_valid (.tip room) base rfl diff
  | @fork m p i l r smaller sample left right below above ihl ihr =>
    rw [place]
    by_cases pass : i < d
    · have room : i < span x.key := pass.trans diff.left
      cases key : bit x.key i <;>
        simp only [candidate,room,pass,key,ite_true,Bool.false_eq_true,ite_false] at diff ⊢
      · have g := place_graft x d l
        have side := g.side pass left (candidate_mem below x.key) diff
        exact .fork smaller (sample.imp_left g.kept) side right (ihl pass diff) above
      · have g := place_graft x d r
        have side := g.side pass right (candidate_mem above x.key) diff
        exact .fork smaller (sample.imp_right g.kept) left side below (ihr pass diff)
    have strict : d < i := by
      apply Nat.lt_of_le_of_ne (Nat.le_of_not_gt pass)
      intro eq
      subst i
      have room := diff.left
      have bad := diff.apart
      cases key : bit x.key d <;>
        simp only [candidate,room,key,ite_true,Bool.false_eq_true,ite_false] at bad
      · exact bad (left _ (candidate_mem below x.key)).2.symm
      exact bad (right _ (candidate_mem above x.key)).2.symm
    rw [ite_eq_right pass]
    have prev : Good (d+1) (.fork p i l r) := .fork strict sample left right below above
    exact split_valid prev base (candidate_mem prev x.key) diff

end BeeKEMVariants.Dynamic.Directory.Tree

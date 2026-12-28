module

public import Proofs.BeeKEM.Security.GeneralAncestors

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all : View} {b t l r : Tree U P} {u x : U} {d : Nat}
    {m : Patch P} {ds : List P.PK} {M : Finset U}
    {v : Version P} {p : P.PK}

namespace Account

def Located (N : Network U P) (all : View) (x : U) (test : Prop) (v : Version P) : Prop :=
  ∃ a b, Account N all x (.node a b [v]) ∧
    ((a.node b []).Member x → test)

theorem Located.move {A B : Prop} (h : Located N all x A v) (carry : A → B) :
    Located N all x B v := by
  obtain ⟨a,c,src,keep⟩ := h
  exact ⟨a,c,src,carry ∘ keep⟩

theorem locate (src : Account N all x (b.install u m))
    (pf : b.Perfect) (mem : b.Member u) (len : m.layers.length = b.depth)
    (atD : m.layers.reverse[d]? = some v) : Located N all x (Together u x (d+1) b) v := by
  have inside := (List.getElem?_eq_some_iff.mp atD).choose
  rw [List.length_reverse,len] at inside
  induction b generalizing m with
  | empty | tomb | leaf => exact (Nat.not_lt_zero _ inside).elim
  | node a c w ia ic =>
    obtain ⟨q,_ | ⟨z,tail⟩⟩ := m
    · contradiction
    change tail.length + 1 = a.depth + 1 at len
    have la := Nat.succ.inj len
    have hu : (a.node c w).key u ≠ none := Option.ne_none_iff_exists'.mpr mem
    rw [Tree.depth] at inside
    change (z :: tail).reverse[d]? = some v at atD
    rw [List.reverse_cons] at atD
    rcases (Nat.le_of_lt_succ inside).eq_or_lt with eq | lt
    · subst d
      rw [List.getElem?_append_right (by simp [la])] at atD
      simp [la] at atD
      subst z
      have root : ∃ l r, (a.node c w).install u ⟨q,v :: tail⟩ = .node l r [v] := by
        rw [Tree.install]
        split
        · rename_i miss
          have live : c.key u ≠ none := by simpa only [Tree.key,miss,Option.none_or] using hu
          rw [ite_eq_right live]
          exact ⟨_,_,rfl⟩
        · exact ⟨_,_,rfl⟩
      obtain ⟨l,r,shape⟩ := root
      rw [shape] at src
      refine ⟨l,r,src,fun present ↦ Together.of_depth hu ?_ le_rfl⟩
      intro no
      have gone := (Tree.key_install_none (a.node c w) u x ⟨q,v :: tail⟩).mpr no
      rw [shape] at gone
      exact Option.ne_none_iff_exists'.mpr present gone
    rw [List.getElem?_append_left (by simp [la,lt])] at atD
    by_cases ha : a.key u = none
    · have live : c.key u ≠ none := by simpa only [Tree.key,ha,Option.none_or] using hu
      rw [Tree.install,ite_eq_left ha,ite_eq_right live] at src
      exact (ic (m := ⟨q,tail⟩) src.2.1 pf.2.1 (Option.ne_none_iff_exists'.mp live)
        (la.trans pf.2.2) atD (lt.trans_eq pf.2.2)).move fun h ↦ .inr (.inr h)
    rw [Tree.install,ite_eq_right ha] at src
    exact (ia (m := ⟨q,tail⟩) src.1 pf.1 (Option.ne_none_iff_exists'.mp ha)
      la atD lt).move fun h ↦ .inr (.inl h)

end Account

end Proofs.BeeKEM.Security

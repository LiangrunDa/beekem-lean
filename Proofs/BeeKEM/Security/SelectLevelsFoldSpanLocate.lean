module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanNext

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all : View} {b t l r : Tree U P} {u x : U} {d : Nat}
    {m : Patch P} {ds : List P.PK} {M : Finset U}
    {v : Version P} {p : P.PK}

namespace Through

variable {via goal : P.PK}

theorem locate (src : Through N all x p via goal (b.install u m))
    (pf : b.Perfect) (uniq : b.Unique) (mem : b.Member u) (len : m.layers.length = b.depth)
    (atD : m.layers.reverse[d]? = some v) (own : HasPersonal N all x p)
    (path : Route (broadcasts N all) via v.pk) (last : Route (broadcasts N all) v.pk goal) :
    Together u x (d+1) b ∧ (b.install u m).key x = some p := by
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
      rw [shape] at src ⊢
      have leaf := src.2.2 v rfl own path last
      refine ⟨Together.of_depth hu ?_ le_rfl,leaf⟩
      intro no
      have gone := (Tree.key_install_none (a.node c w) u x ⟨q,v :: tail⟩).mpr no
      rw [shape,leaf] at gone
      contradiction
    rw [List.getElem?_append_left (by simp [la,lt])] at atD
    by_cases ha : a.key u = none
    · have live : c.key u ≠ none := by simpa only [Tree.key,ha,Option.none_or] using hu
      rw [Tree.install,ite_eq_left ha,ite_eq_right live] at src ⊢
      obtain ⟨near,leaf⟩ := ic (m := ⟨q,tail⟩) src.2.1 pf.2.1 uniq.2.1
        (Option.ne_none_iff_exists'.mp live) (la.trans pf.2.2) atD (lt.trans_eq pf.2.2)
      have out := (uniq.2.2 x).resolve_right near.live.2
      exact ⟨.inr (.inr near),by rw [Tree.key,out,Option.none_or]; exact leaf⟩
    rw [Tree.install,ite_eq_right ha] at src ⊢
    obtain ⟨near,leaf⟩ := ia (m := ⟨q,tail⟩) src.1 pf.1 uniq.1
      (Option.ne_none_iff_exists'.mp ha) la atD lt
    exact ⟨.inr (.inl near),by
      rw [Tree.key]
      exact (congrArg (fun h : Option P.PK ↦ h.or (c.key x)) leaf).trans rfl⟩

end Through

end Proofs.BeeKEM.Security

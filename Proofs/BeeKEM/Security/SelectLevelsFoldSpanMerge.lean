module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanLocate

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all : View} {b t l r : Tree U P} {u x : U} {d : Nat}
    {m : Patch P} {ds : List P.PK} {M : Finset U}
    {v : Version P} {p : P.PK}

namespace Through

variable {via goal : P.PK}

def Supports (N : Network U P) (all : View) (x : U) (p via goal : P.PK) (M : Finset U)
    (t : Tree U P) (test : Prop) (v : Version P) : Prop :=
  HasPersonal N all x p → Route (broadcasts N all) via v.pk → Route (broadcasts N all) v.pk goal →
    test ∧ (x ∉ M → ∀ q, t.key x = some q → Route (broadcasts N all) q v.pk → p = q)

theorem Supports.move {A B : Prop} (h : Supports N all x p via goal M t A v)
    (carry : A → B) (key : ∀ q, b.key x = some q → t.key x = some q) :
    Supports N all x p via goal M b B v := by
  intro own path last
  obtain ⟨test,agree⟩ := h own path last
  exact ⟨carry test,fun old q leaf ↦ agree old q (key q leaf)⟩

theorem merge {w : List (Version P)}
    (hl : Through N all x p via goal (sweep M l)) (hr : Through N all x p via goal (sweep M r))
    (dst : Indexed N all (Tree.mergeNode l r w ds (some v)))
    (ready : Supports N all x p via goal M (Tree.mergeNode l r w ds (some v)) (Shared M u x d t) v)
    (keep : ∀ a, t.key a ≠ none → (l.node r []).key a ≠ none) :
    Through N all x p via goal (sweep M (Tree.mergeNode l r w ds (some v))) := by
  simp only [Tree.mergeNode] at dst ready ⊢
  split
  · split
    · rename_i eq cover
      simp only [eq, cover, ↓reduceIte] at dst ready
      rw [sweep]
      split
      · exact blank hl hr
      · rename_i clean
        refine ⟨hl,hr,?_⟩
        intro z hz own path last
        cases hz
        obtain ⟨⟨y,why,near⟩,agree⟩ := ready own path last
        have live := keep _ near.live.2
        have old : y ∉ M := by
          intro tag
          have dirty := marked.of_key tag live
          rw [marked] at dirty
          exact clean dirty
        have eqY := why.resolve_right old
        subst y
        obtain ⟨q,leaf⟩ := Option.ne_none_iff_exists'.mp live
        obtain ⟨target,toV,route⟩ := dst.up (x := x) (p := q) leaf
        have same : target = v.pk := List.mem_singleton.mp toV
        have key := agree old q leaf (same ▸ route)
        simpa only [Tree.key,sweep.key,key] using leaf
    · rw [sweep]
      simp only [ite_self]
      exact blank hl hr
  · rw [sweep]
    split
    · exact blank hl hr
    · exact ⟨hl,hr,by simp⟩

theorem merge_at {w : List (Version P)} {z : Option (Version P)}
    (hl : Through N all x p via goal (sweep M l)) (hr : Through N all x p via goal (sweep M r))
    (dst : Indexed N all (Tree.mergeNode l r w ds z))
    (src : ∀ v, z = some v →
      Supports N all x p via goal M (Tree.mergeNode l r w ds z) (Shared M u x d t) v)
    (keep : ∀ a, t.key a ≠ none → (l.node r []).key a ≠ none) :
    Through N all x p via goal (sweep M (Tree.mergeNode l r w ds z)) := by
  cases z with
  | none =>
    rw [Tree.mergeNode,sweep]
    split <;> exact blank hl hr
  | some v => exact merge hl hr dst (src v rfl) keep

end Through

end Proofs.BeeKEM.Security

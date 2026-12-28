module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoRoom

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

namespace room

theorem fill (pf : t.Perfect) (packed : Packed t) (unique : t.Unique) (has : t.space = true)
    (live : t.key u ≠ none) (out : t.key x = none) (ne : u ≠ x) (p : P.PK) (d : Nat) :
    room u d (t.fill x p) = room u d t - 1 ∧
      (Together u x d (t.fill x p) ↔ 0 < room u d t) := by
  induction t with
  | node a c w ia ic =>
    by_cases high : a.depth < d
    · have le : (a.node c w).depth ≤ d := high
      have cap := (capacity pf).2.mp has
      have left : occupied (a.node c w) < 2^d :=
        cap.trans_le (Nat.pow_le_pow_right (by decide) le)
      have stay : ((a.node c w).fill x p).key u ≠ none := by
        rw [Tree.key_fill_other _ _ ne]
        exact live
      have fresh : ((a.node c w).fill x p).key x ≠ none := by
        rw [Tree.key_fill_self has out]
        simp
      rw [top u (show ((a.node c w).fill x p).depth ≤ d by simpa using le),
        top u le,occupied_fill has,Nat.sub_add_eq]
      exact ⟨rfl,iff_of_true (Together.of_depth stay fresh (by simpa using le))
        (Nat.sub_pos_of_lt left)⟩
    have le := le_of_not_gt high
    have left (w' : List (Version P)) {l r : Tree U P} (depth : l.depth = a.depth)
        (hu : l.key u ≠ none) (ok : (l.node r w').Unique) :
        Together u x d (l.node r w') ↔ Together u x d l :=
      ⟨fun z ↦ z.left ok hu (le.trans_eq depth.symm),fun z ↦ .inr (.inl z)⟩
    have right (w' : List (Version P)) {l r : Tree U P} (depth : l.depth = a.depth)
        (hu : l.key u = none) :
        Together u x d (l.node r w') ↔ Together u x d r :=
      ⟨fun z ↦ z.right hu (le.trans_eq depth.symm),fun z ↦ .inr (.inr z)⟩
    obtain ⟨ao,co⟩ := Tree.none_children out
    have done := Tree.unique_fill unique out p
    by_cases ha : a.key u = none
    · have hc : c.key u ≠ none := by simpa only [Tree.key,ha,Option.none_or] using live
      rw [Tree.fill]
      split_ifs with free vacant
      · rw [right _ rfl ha]
        simp only [room,high,ha,↓reduceIte]
        exact ic pf.2.1 packed.2.1 unique.2.1 free hc co
      · have miss : (a.fill x p).key u = none := (Tree.key_fill_other _ _ ne).trans ha
        rw [right _ (Tree.depth_fill ..) miss]
        simp only [room,Tree.depth_fill,high,ha,miss,↓reduceIte,
          full pf.2.1 free (le.trans_eq pf.2.2) u]
        exact ⟨trivial,iff_of_false (fun z ↦ z.live.2 co) (Nat.lt_irrefl _)⟩
      · exact ((Bool.or_eq_true ..).mp has).elim (fun sa ↦ (vacant sa).elim)
          (fun sc ↦ (free sc).elim)
    rw [Tree.fill] at done ⊢
    split_ifs at done ⊢ with free vacant
    · have no : a.space ≠ true := fun sa ↦ ha (packed.2.2 sa free u)
      rw [left _ rfl ha done]
      simp only [room,high,ha,↓reduceIte,full pf.1 no le u]
      exact ⟨trivial,iff_of_false (fun z ↦ z.live.2 ao) (Nat.lt_irrefl _)⟩
    · have keep : (a.fill x p).key u ≠ none := by rwa [Tree.key_fill_other _ _ ne]
      rw [left _ (Tree.depth_fill ..) keep done]
      simp only [room,Tree.depth_fill,high,ha,keep,↓reduceIte]
      exact ia pf.1 packed.1 unique.1 vacant ha ao
    · exact ((Bool.or_eq_true ..).mp has).elim (fun sa ↦ (vacant sa).elim)
        (fun sc ↦ (free sc).elim)
  | empty => exact (live rfl).elim
  | leaf | tomb => contradiction

theorem add (pf : t.Perfect) (packed : Packed t) (unique : t.Unique) (has : t.space = true)
    (live : t.key u ≠ none) (out : t.key x = none) (ne : u ≠ x) (p : P.PK) (d : Nat) :
    room u d (t.addMember x p) = room u d t - 1 ∧
      (Together u x d (t.addMember x p) ↔ 0 < room u d t) := by
  have stay : (t.fill x p).key u ≠ none := by rwa [Tree.key_fill_other _ _ ne]
  rw [Tree.addMember,show t.grow = t by simp [Tree.grow,has],grow stay,Together.grow]
  exact fill pf packed unique has live out ne p d

end room

end Proofs.BeeKEM.Security.Proximity

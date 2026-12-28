module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoObserve

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {ms : List (Message U P)} {ys : List U}

theorem observe_reblank (free : u ∉ ys) (d : Nat) (t : Tree U P) (x : U) :
    observe u x d (Batch.reblank t ys) =
      if x ∈ ys then (observe u x d t).drop else observe u x d t := by
  induction ys generalizing t with
  | nil => simp [Batch.reblank]
  | cons y ys ih =>
    obtain ⟨ne,absent⟩ := not_or.mp (mt List.mem_cons.mpr free)
    change observe u x d (Batch.reblank (t.removeMember y) ys) = _
    simp only [ih absent,List.mem_cons]
    by_cases eq : x = y
    · subst y
      rw [observe_remove ne,ite_eq_left (Or.inl rfl)]
      split <;> rfl
    · simp only [observe,room.remove _ ne,Tree.key_remove,eq,↓reduceIte,
        Together.remove t ne eq,false_or]

namespace Ready

theorem merge (h : Ready u t) (fixed : ∀ z ∈ ms, Fixed u z) (k : P.PK) (d : Nat) :
    (Batch.merge t ms).key u ≠ none ∧
    Layout.Before (layout u d (Batch.merge t ms)) (Layout.pass (layout u d t) ms) := by
  obtain ⟨next,eq⟩ := h.pass fixed d
  have keep : u ∉ ms.filterMap Message.removed := by
    intro mem
    obtain ⟨z,hz,out⟩ := List.mem_filterMap.mp mem
    apply (fixed z hz).2
    cases z <;> simp_all only [Message.removed,Message.Removes,reduceCtorEq,Option.some.injEq]
  unfold Batch.merge
  dsimp only
  constructor
  · rw [Batch.key_finish,Batch.key_reblank,ite_eq_right keep,Batch.key_reorder]
    exact next.live
  obtain ⟨_,fit⟩ := next.fits
  intro x
  have same (xs : List U) : observe u x d (Batch.reorder (Batch.pass t ms) xs) =
      Layout.pass (layout u d t) ms x := by
    rw [← observe_skeleton k,skeleton.reorder,observe_skeleton,← eq]
    rfl
  change State.Before (observe u x d _) _
  rw [← observe_skeleton k,skeleton.finish k ((fit.reorder _).reblank _).space,observe_skeleton,
    observe_reblank keep,same]
  split
  · rename_i someOut
    exact (Layout.recent_pass _ (.inr someOut)).drop_le
  · exact State.Before.refl _

end Ready

end Proofs.BeeKEM.Security.Proximity

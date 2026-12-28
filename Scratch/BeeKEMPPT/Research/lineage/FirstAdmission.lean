import Scratch.BeeKEMPPT.Research.lineage.LateWindow

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing.LateWindow.Admission

open Finset
variable {U : Type} [DecidableEq U] {P : Suite}
  {N : Network U P} {all s t : View} {x : U} {i d : Nat}

noncomputable def active (N : Network U P) (x : U) (s : View) : View := by
  classical
  exact s.filter fun i ↦ (N.materialize (N.dag.atEvent i)).Member x

theorem mem_active : i ∈ active N x s ↔
    i ∈ s ∧ (N.materialize (N.dag.atEvent i)).Member x := by
  classical
  exact mem_filter

theorem first (valid : N.dag.past d ⊆ s ∨ (N.msg d).Adds x ∧
    ∀ j ∈ N.dag.past d, (N.materialize (N.dag.atEvent j)).Member x → j ∈ s)
    (new : i ∈ active N x (s ∪ N.dag.atEvent d) \ s) : i = d := by
  obtain ⟨hit,gone⟩ := mem_sdiff.mp new
  obtain ⟨inside,live⟩ := mem_active.mp hit
  have entry := (mem_union.mp inside).resolve_left gone
  exact (mem_insert.mp entry).resolve_right (fun h ↦ gone (valid.elim
    (fun included ↦ included h) (fun invite ↦ invite.2 _ h live)))

theorem received {g : Group U P} (legal : g.ready x d = true) (sent : d ∈ g.whole.seen)
    (new : i ∈ active g.whole.net x ((g.receive x d sent).inbox x) \ g.inbox x) : i = d := by
  rw [g.inbox_receive] at new
  exact first (((g.ready_iff _ _).mp legal).2.2.imp_right (g.invited_iff _ _).mp) new

theorem delta (mv : Move N all x s t) : (active N x t \ s).card ≤ 1 := by
  obtain ⟨_,_,d,_,_,rfl,_,valid⟩ := mv
  refine le_trans (card_le_card (show active N x (s ∪ N.dag.atEvent d) \ s ⊆ {d} from ?_))
    (card_singleton d).le
  intro j hj
  exact mem_singleton.mpr (first valid hj)

theorem cost (state : Nat → View) {n : Nat}
    (steps : ∀ j < n, state (j+1) = state j ∨ Move N all x (state j) (state (j+1))) :
    (active N x (state n) \ state 0).card ≤ n := by
  induction n with
  | zero =>
    rw [Nat.le_zero,Finset.card_eq_zero,Finset.sdiff_eq_empty_iff_subset]
    exact fun _ h ↦ (mem_active.mp h).1
  | succ n ih =>
    have old := ih (fun j hj ↦ steps j (Nat.lt_succ_of_lt hj))
    rcases steps n (Nat.lt_succ_self _) with eq | mv
    · rw [eq]
      exact old.trans (Nat.le_succ _)
    have sub : active N x (state (n+1)) \ state 0 ⊆
        (active N x (state n) \ state 0) ∪ (active N x (state (n+1)) \ state n) := by
      intro j hj
      obtain ⟨h,miss⟩ := mem_sdiff.mp hj
      by_cases before : j ∈ state n
      · exact mem_union_left _ (mem_sdiff.mpr
          ⟨mem_active.mpr ⟨before,(mem_active.mp h).2⟩,miss⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,before⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add old (delta mv)))

#print axioms first
#print axioms received
#print axioms cost

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing.LateWindow.Admission

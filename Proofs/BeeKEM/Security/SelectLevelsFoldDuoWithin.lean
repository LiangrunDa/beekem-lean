module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoAuthors

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

structure Within (N : Network U P) (s : View) (S : Finset U) : Prop where
  creator : N.creator ∈ S
  join : ∀ j ∈ s, ∀ x, (N.msg j).Adds x → x ∈ S

namespace Within

variable {S : Finset U}

omit [DecidableEq U] in
theorem subset (h : Within N s S) (sub : v ⊆ s) : Within N v S :=
  ⟨h.creator,fun j hj ↦ h.join j (sub hj)⟩

theorem member (h : Within N s S) (honest : N.Honest K ops all) (sub : s ⊆ all)
    (live : (N.materialize s).Member x) : x ∈ S := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := N.dag.prior_lt hs
      have prev := ih _ lt (h.subset lt.1) (lt.1.trans sub)
      by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
      · obtain ⟨i,hi,eq⟩ := event
        obtain ⟨enabled,send⟩ := honest _ (sub hi)
        rw [eq,N.dag.prior_event] at prev
        rw [eq,Network.at_event,send,Action.apply_send,
          ← Action.applyOne_send (materialize_fits _ _).perfect enabled,← send,
          Batch.one_member] at live
        exact live.1.elim prev (h.join i hi x)
      have fork : N.dag.Fork s := ⟨hs,fun i hi he ↦ event ⟨i,hi,he⟩⟩
      rcases ((N.fork_membership fork x).mp live).1 with was|⟨j,hj,join⟩
      · exact prev was
      exact h.join j (N.dag.batch_sub _ hj) x join
    rw [Finset.not_nonempty_iff_eq_empty.mp hs,Network.start] at live
    have eq : x = N.creator := by simpa [Tree.Member,Tree.createGroup,Tree.key] using live
    exact eq.symm ▸ h.creator

theorem author (h : Within N s S) (honest : N.Honest K ops all)
    (sub : s ⊆ all) (closed : N.dag.Closed s) (hi : i ∈ s) : (ops i).author ∈ S := by
  have enabled := (honest _ (sub hi)).1
  apply (h.subset (closed i hi)).member honest ((closed i hi).trans sub)
  cases act : ops i <;> rw [act] at enabled
  · exact enabled.1
  · exact enabled.1
  · exact enabled

omit [DecidableEq U] in
theorem two (few : S.card ≤ 2) {a b c : U} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ac : a ≠ c) (bc : b ≠ c) : a = b := by
  by_contra ab
  classical
  have sub : ({a,b,c} : Finset U) ⊆ S :=
    Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc))
  have size : ({a,b,c} : Finset U).card ≤ 2 := (Finset.card_le_card sub).trans few
  simp [ab,ac,bc] at size

theorem pair (h : Within N s S) (auth : Authored N ops all)
    (honest : N.Honest K ops all) (sub : s ⊆ all) (closed : N.dag.Closed s)
    (few : S.card ≤ 2) : SeesChanges N s := by
  intro i hi u path retired sent j hj lt fixed critical
  have non := critical.structural
  have authorU := update_author honest (sub hi) sent
  have inU := authorU ▸ h.author honest sub closed hi
  have inA := h.author honest sub closed hj
  obtain ⟨enabled,send⟩ := honest _ (sub hj)
  have other := auth.other _ (sub hj)
  apply auth.order _ (sub hj) _ (sub hi) lt
  rw [authorU]
  rw [Network.isUpdate,send] at non
  rw [send] at fixed
  cases he : ops j with
  | add a y k =>
    rw [he] at fixed enabled inA
    have ok : a ≠ y := by
      rintro rfl
      exact Option.ne_none_iff_exists'.mpr enabled.1 enabled.2
    exact two few inA inU (h.join j hj y (by rw [send,he]; exact rfl)) ok fixed.1
  | remove a y =>
    rw [he] at fixed other enabled inA
    have inY := (h.subset (closed j hj)).member honest ((closed j hj).trans sub)
      (x := y) enabled.2
    exact two few inA inU inY other fixed.2
  | update => simp [he,Action.send] at non

end Within

end Proofs.BeeKEM.Security.Proximity

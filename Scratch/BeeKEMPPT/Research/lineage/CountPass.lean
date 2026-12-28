import Proofs.BeeKEM.Security.GeneralErasure
import Proofs.BeeKEM.Security.GeneralOrder
import Proofs.BeeKEM.Security.NetworkDepth

namespace Proofs.BeeKEM.Security.PassCounts

open Finset

variable {U : Type} [DecidableEq U] [Fintype U] {P : Suite}
    {F G : Tree U P} {M : Finset U} {n : Nat} {m : Message U P}
    {ms ns : List (Message U P)}

noncomputable def φ (a b r : Prop) : Nat := by
  classical
  exact if a then (if b then 0 else 1) + (if r then 1 else 0) else 0

noncomputable def pay (a i : Prop) : Nat := by
  classical
  exact if i ∧ ¬a then 1 else 0

private theorem φ_visible (a b r i d : Prop) :
    φ ((a ∨ i) ∧ ¬d) ((b ∨ i) ∧ ¬d) (r ∨ d) + pay b i ≤
    φ a b r + 2 * pay a i := by
  classical
  by_cases dd : d
  · by_cases aa : a <;> by_cases bb : b <;> by_cases ii : i <;>
      simp [φ,pay,aa,bb,dd,ii]
  by_cases ii : i
  · by_cases aa : a <;> by_cases bb : b <;> by_cases rr : r <;>
      simp [φ,pay,aa,bb,dd,ii,rr]
  simp [pay,dd,ii]

private theorem φ_hidden (a b r i d : Prop) :
    φ ((a ∨ i) ∧ ¬d) b r ≤ φ a b r + 2 * pay a i := by
  classical
  by_cases dd : d
  · simp [φ,dd]
  by_cases aa : a
  · simp [φ,pay,aa,dd]
  by_cases ii : i
  · by_cases bb : b <;> by_cases rr : r <;> simp [φ,pay,aa,bb,dd,ii,rr]
  simp [φ,pay,aa,dd,ii]

private theorem φ_cut (a b r : Prop) :
    φ a (b ∧ ¬r) False ≤ φ a b r := by
  classical
  by_cases aa : a <;> by_cases bb : b <;> by_cases rr : r <;>
    simp [φ,aa,bb,rr]

noncomputable def potential (A B : Tree U P) (R : Finset U) :=
  ∑ x : U, φ (A.Member x) (B.Member x) (x ∈ R)

def Bound (n : Nat) (A B : Tree U P) (R : Finset U) : Prop :=
  n + occupied B + potential A B R ≤ 2 * occupied A

theorem cost (A : Tree U P) (e : Message U P) :
    occupied (Batch.applyOne A e) =
      occupied A + ∑ x : U, pay (A.Member x) (e.Adds x) := by
  classical
  cases e with
  | add y k =>
    have single : (∑ x : U, pay (A.Member x) ((Message.add y k).Adds x)) =
        pay (A.Member y) True := by
      rw [sum_eq_single y]
      · simp [Message.Adds]
      · intro x _ ne
        simp [pay,Message.Adds,ne]
      · simp
    rw [single,Batch.applyOne]
    split <;> rename_i h <;> simp [pay,Tree.Member,h,occupied_add,← Option.ne_none_iff_exists']
  | remove => simp [Batch.applyOne,occupied_remove,Message.Adds,pay]
  | update => simp [Batch.applyOne,occupied_splice,Message.Adds,pay]

theorem Bound.keep (h : Bound n F G M) (e : Message U P) :
    Bound n (Batch.applyOne F e) (Batch.applyOne G e) (M ∪ removedUsers [e]) := by
  have fee :=
    sum_le_sum (s := (univ : Finset U)) (fun x _ ↦
      φ_visible (F.Member x) (G.Member x) (x ∈ M) (e.Adds x) (e.Removes x))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at fee
  unfold Bound potential at h ⊢
  simp only [cost,Batch.one_member,mem_union,mem_removedUsers,List.mem_singleton,
    exists_eq_left]
  omega

theorem Bound.skip (h : Bound n F G M) (e : Message U P) :
    Bound n (Batch.applyOne F e) G M := by
  have fee :=
    sum_le_sum (s := (univ : Finset U)) (fun x _ ↦
      φ_hidden (F.Member x) (G.Member x) (x ∈ M) (e.Adds x) (e.Removes x))
  rw [sum_add_distrib,← mul_sum] at fee
  unfold Bound potential at h ⊢
  simp only [cost,Batch.one_member]
  omega

theorem Bound.pass (h : Bound n F G M) (sub : ns.Sublist ms) :
    Bound n (Batch.pass F ms) (Batch.pass G ns) (M ∪ removedUsers ns) := by
  induction sub generalizing M F G with
  | slnil => simpa [Batch.pass,removedUsers] using h
  | cons e _ ih => exact ih (h.skip e)
  | cons_cons e _ ih =>
    rename_i a _ _
    have append : removedUsers (e :: a) = removedUsers [e] ∪ removedUsers a := by
      ext y
      simp [mem_removedUsers, or_and_right, exists_or]
    rw [append,← union_assoc]
    exact ih (h.keep e)

omit [Fintype U] in
theorem occupied_merge (A : Tree U P) (xs : List (Message U P)) :
    occupied (Batch.merge A xs) = occupied (Batch.pass A xs) := by
  have reorder (T : Tree U P) (ys : List U) : occupied (Batch.reorder T ys) = occupied T := by
    induction ys generalizing T with
    | nil => rfl
    | cons y ys ih =>
      rw [Batch.reorder,List.foldl_cons,← Batch.reorder,ih,Batch.reinsert]
      split
      · rfl
      · exact occupied_splice _ _ _ _
  have reblank (T : Tree U P) (ys : List U) : occupied (Batch.reblank T ys) = occupied T := by
    induction ys generalizing T with
    | nil => rfl
    | cons y ys ih =>
      rw [Batch.reblank,List.foldl_cons,← Batch.reblank,ih,occupied_remove]
  have finish (T : Tree U P) : occupied (Batch.finish T) = occupied T := by
    unfold Batch.finish
    split <;> rfl
  simp only [Batch.merge,finish,reblank,reorder]

theorem Bound.end_batch (h : Bound n F (Batch.pass G ns) (removedUsers ns)) :
    Bound n F (Batch.merge G ns) ∅ := by
  have cut : potential F (Batch.merge G ns) ∅ ≤ potential F (Batch.pass G ns) (removedUsers ns) := by
    unfold potential
    apply sum_le_sum
    intro x _
    have same : (Batch.merge G ns).Member x ↔ (Batch.pass G ns).Member x ∧ x ∉ removedUsers ns := by
      simp only [Tree.Member,Batch.key_merge,removedUsers,List.mem_toFinset]
      split <;> simp_all
    rw [same,show (x ∈ (∅ : Finset U)) = False by simp]
    exact φ_cut _ _ _
  unfold Bound at h ⊢
  rw [occupied_merge]
  omega

theorem Bound.start (T : Tree U P) : Bound (occupied T) T T ∅ := by
  classical
  have zero : potential T T ∅ = 0 := by
    apply sum_eq_zero
    intro x _
    by_cases hx : T.Member x <;> simp [φ,hx]
  unfold Bound
  rw [zero]
  omega

theorem Bound.clean (h : Bound n F G M) : Bound n F G ∅ := by
  classical
  have cut : potential F G ∅ ≤ potential F G M := by
    apply sum_le_sum
    intro x _
    by_cases hx : F.Member x <;> simp [φ,hx]
  unfold Bound at h ⊢
  omega

variable {N : Network U P} {s b all J : View} {K : Keys P} {ops : Nat → Action U P}

theorem compare (hon : N.Honest K ops all) (inc : s ⊆ all) (bar : Barrier N.dag b s)
    (sub : ((s \ b).sort.map N.msg).Sublist ms) :
    Bound (occupied (N.materialize b)) (Batch.pass (N.materialize b) ms)
      (N.materialize s) ∅ := by
  induction s using Finset.strongInductionOn generalizing ms with
  | _ s ih =>
    by_cases eq : s = b
    · subst s
      have zero : ([] : List (Message U P)).Sublist ms := List.nil_sublist _
      exact ((Bound.start (N.materialize b)).pass zero).clean
    have hs : s.Nonempty := (Finset.sdiff_nonempty.mpr
      (show ¬ s ⊆ b from fun le ↦ eq (Finset.Subset.antisymm le bar.sub))).mono Finset.sdiff_subset
    have lt := N.dag.prior_lt hs
    rw [bar.split_sort eq,List.map_append] at sub
    obtain ⟨ys,zs,rfl,old,new⟩ := List.append_sublist_iff.mp sub
    have start := ih _ lt (lt.1.trans inc) (bar.restrict (bar.le_prior eq) lt.1) old
    have next := start.pass new
    rw [empty_union] at next
    rw [Batch.pass,List.foldl_append,← Batch.pass,← Batch.pass]
    by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
    · obtain ⟨i,hi,he⟩ := event
      obtain ⟨enabled,send⟩ := hon _ (inc hi)
      have same : N.materialize s = Batch.pass (N.materialize (N.dag.prior s)) (N.payload s) := by
        rw [he,Network.at_event,N.dag.prior_event,Network.payload,N.dag.batch_event,
          Finset.sort_singleton,List.map_singleton,Batch.pass,List.foldl_cons,List.foldl_nil,
          send,Action.apply_send,Action.applyOne_send (materialize_fits _ _).perfect enabled]
      rw [same]
      exact next.clean
    have fork : N.dag.Fork s := ⟨hs,fun i hi he ↦ event ⟨i,hi,he⟩⟩
    rw [Network.at_fork fork]
    exact next.end_batch

theorem twice (hon : N.Honest K ops all) (inc : J ⊆ all) (sub : J ⊆ s)
    (bar : Barrier N.dag b J) :
    occupied (N.materialize b) + occupied (N.materialize J) ≤
      2 * occupied (Batch.pass (N.materialize b) ((s \ b).sort.map N.msg)) := by
  have ss : ((J \ b).sort).Sublist ((s \ b).sort) := by
    apply List.sublist_of_subperm_of_sortedLE _ (sortedLT_sort _).sortedLE (sortedLT_sort _).sortedLE
    apply (sort_nodup _ _).subperm
    intro i hi
    exact (mem_sort _).mpr (sdiff_subset_sdiff_left b sub ((mem_sort _).mp hi))
  have cmp := compare hon inc bar (ss.map N.msg)
  exact le_trans (Nat.le_add_right _ _) cmp

#print axioms twice

theorem twice_window (hon : N.Honest K ops all) (inc : s ⊆ all)
    (lower : N.dag.prior s ⊆ J) (upper : J ⊆ s) :
    occupied (N.materialize (N.dag.prior s)) + occupied (N.materialize J) ≤
      2 * occupied (N.materialize s) := by
  by_cases hs : s.Nonempty
  · have bar := (Barrier.split_of_nonempty N.dag hs).restrict lower upper
    have fee := twice hon (upper.trans inc) upper bar
    rw [prior_diff_batch,← Network.payload] at fee
    by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
    · obtain ⟨i,hi,he⟩ := event
      obtain ⟨enabled,send⟩ := hon _ (inc hi)
      rw [he,N.dag.prior_event,Network.payload,N.dag.batch_event,
        Finset.sort_singleton,List.map_singleton,Batch.pass,List.foldl_cons,List.foldl_nil,
        send,Action.applyOne_send (materialize_fits _ _).perfect enabled] at fee
      rw [he,N.dag.prior_event,Network.at_event,send,Action.apply_send]
      exact fee
    have fork : N.dag.Fork s := ⟨hs,fun i hi he ↦ event ⟨i,hi,he⟩⟩
    rw [Network.at_fork fork,occupied_merge]
    exact fee
  have es := Finset.not_nonempty_iff_eq_empty.mp hs
  have ej := Finset.subset_empty.mp (show J ⊆ ∅ by rwa [es] at upper)
  simp [es,ej,DAG.prior,two_mul]

#print axioms twice_window

end Proofs.BeeKEM.Security.PassCounts

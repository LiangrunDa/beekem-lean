module

public import Proofs.BeeKEM.Security.GeneralErasure

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {s all : View} {i : Nat} {xs ys : List Nat}

def FollowsRemovals (N : Network U P) (s : View) : Prop :=
  ∀ i ∈ s, N.isUpdate i = true →
    ((∀ j ∈ s, j < i → N.isUpdate j = false → j ∈ N.dag.past i) ∧
      NoReadd N (s ∩ N.dag.past i)) ∨
    ((∀ j ∈ s, j < i → ∀ x, (N.msg j).Removes x → j ∈ N.dag.past i) ∧
      ∀ j ∈ s, j < i → ∀ d ∈ s, d < i → ∀ x, (N.msg j).Adds x → ¬ (N.msg d).Removes x)

theorem Tracks.follows (h : Tracks N s) : FollowsRemovals N s :=
  fun i hi up ↦ .inl (h i hi up)

theorem FollowsRemovals.subset (h : FollowsRemovals N all) (sub : s ⊆ all) :
    FollowsRemovals N s := by
  intro i hi up
  rcases h i (sub hi) up with ⟨seen, no⟩ | ⟨seen, no⟩
  · exact .inl ⟨fun j hj ↦ seen j (sub hj), no.subset (Finset.inter_subset_inter_right sub)⟩
  · exact .inr ⟨fun j hj ↦ seen j (sub hj), fun j hj lt d hd ↦ no j (sub hj) lt d (sub hd)⟩

theorem FollowsRemovals.of_removals_last
    (late : ∀ i ∈ s, N.isUpdate i = true → ∀ j ∈ s, j < i → (N.msg j).removed = none) :
    FollowsRemovals N s := by
  intro i hi up
  have no (j) (hj : j ∈ s) (lt : j < i) (x) : ¬ (N.msg j).Removes x := by
    have hh := late i hi up j hj lt
    cases he : N.msg j <;> simp [he, Message.Removes, Message.removed] at hh ⊢
  exact .inr ⟨fun j hj lt x rem ↦ (no j hj lt x rem).elim, fun _ _ _ d hd lt x _ ↦ no d hd lt x⟩

theorem NoRemovals.follows (h : NoRemovals N s) : FollowsRemovals N s :=
  .of_removals_last fun _ _ _ j hj _ ↦ h j hj

theorem sorted_prefix (eq : s.sort = xs ++ i :: ys) :
    i ∈ s ∧ xs.SortedLT ∧ ∀ j, j ∈ xs ↔ j ∈ s ∧ j < i := by
  have pair := s.sortedLT_sort.pairwise
  rw [eq, List.pairwise_append, List.pairwise_cons] at pair
  refine ⟨(Finset.mem_sort (· ≤ ·)).mp (by simp [eq]), List.sortedLT_iff_pairwise.mpr pair.1, ?_⟩
  intro j
  constructor
  · intro hj
    exact ⟨(Finset.mem_sort (· ≤ ·)).mp (by simp [eq, hj]),
      pair.2.2 j hj i (List.mem_cons_self ..)⟩
  · rintro ⟨hj, lt⟩
    have mem : j ∈ s.sort := (Finset.mem_sort _).mpr hj
    rw [eq, List.mem_append, List.mem_cons] at mem
    exact mem.resolve_right fun no ↦ no.elim lt.ne (fun hy ↦ lt.not_gt (pair.2.1.1 j hy))

variable [DecidableEq U]

theorem slots.history {a b : View} (honest : N.Honest K ops all) (sub : a ⊆ all)
    (bar : Barrier N.dag b a) (stable : NoReadd N (a \ b)) (M : Finset U) (k : P.PK) :
    slots M k (N.materialize a) = slots M k (Batch.pass (N.materialize b) ((a \ b).sort.map N.msg)) := by
  simpa only [slots.skeleton_eq] using
    congrArg (slots M k) (skeleton.materialize honest sub bar stable k)

theorem FollowsRemovals.expansion (rule : FollowsRemovals N (N.dag.batch s))
    (honest : N.Honest K ops all) (sub : s ⊆ all) (closed : N.dag.Closed s)
    (eq : (N.dag.batch s).sort = xs ++ i :: ys) (up : N.isUpdate i = true) :
    let M := addedUsers (N.payload s)
    Expansion (slots M N.initial (N.materialize (N.dag.past i)))
      (slots M N.initial (Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg))) := by
  let M := addedUsers (N.payload s)
  let h := N.dag.past i \ N.dag.prior s
  let b := N.materialize (N.dag.prior s)
  obtain ⟨hi, sorted, before⟩ := sorted_prefix eq
  have mem := N.dag.batch_sub s hi
  have past := closed i mem
  have bar := (Barrier.split_of_nonempty N.dag (show s.Nonempty from ⟨_, mem⟩)).past closed
    (i := i) (by rwa [prior_diff_batch])
  have same : h = N.dag.batch s ∩ N.dag.past i := by
    ext j
    rw [← prior_diff_batch]
    simp only [h, Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun a ↦ ⟨⟨past a.1, a.2⟩, a.1⟩, fun a ↦ ⟨a.2, a.1.2⟩⟩
  have inc (j) (hj : j ∈ h) : j ∈ xs := by
    rw [same] at hj
    obtain ⟨hb, hp⟩ := Finset.mem_inter.mp hj
    exact (before _).mpr ⟨hb, N.dag.ranked hp⟩
  have incl (m) (hm : m ∈ h.sort.map N.msg) : m ∈ xs.map N.msg := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    exact List.mem_map_of_mem (inc _ ((Finset.mem_sort _).mp hj))
  have src (stable : NoReadd N h) :
      slots M N.initial (N.materialize (N.dag.past i)) =
        slots M N.initial (Batch.pass b (h.sort.map N.msg)) :=
    slots.history honest (past.trans sub) bar stable _ _
  change Expansion (slots M N.initial (N.materialize (N.dag.past i)))
    (slots M N.initial (Batch.pass b (xs.map N.msg)))
  rcases rule i hi up with ⟨seen, stable⟩ | ⟨seen, apart⟩
  · have filt : h.sort.filter (fun j ↦ !N.isUpdate j) = xs.filter (fun j ↦ !N.isUpdate j) := by
      apply List.SortedLT.eq_of_mem_iff
      · exact List.sortedLT_iff_pairwise.mpr (h.sortedLT_sort.pairwise.filter _)
      · exact List.sortedLT_iff_pairwise.mpr (sorted.pairwise.filter _)
      intro j
      simp only [List.mem_filter, Finset.mem_sort, Bool.not_eq_true']
      constructor
      · exact fun ⟨hj, no⟩ ↦ ⟨inc _ hj, no⟩
      · rintro ⟨hj, no⟩
        obtain ⟨hb, lt⟩ := (before _).mp hj
        exact ⟨same.symm ▸ Finset.mem_inter.mpr ⟨hb, seen j hb lt no⟩, no⟩
    have red : skeleton N.initial (Batch.pass b (h.sort.map N.msg)) =
        skeleton N.initial (Batch.pass b (xs.map N.msg)) := by
      rw [skeleton.pass_filter N, skeleton.pass_filter N N.initial b xs, filt]
    have sameSlots := congrArg (slots M N.initial) red
    simp only [slots.skeleton_eq] at sameSlots
    rw [src (same.symm ▸ stable), sameSlots]
    exact .same (.refl _)
  · have disjoint (x) (hx : x ∈ addedUsers (xs.map N.msg)) :
        x ∉ removedUsers (xs.map N.msg) := by
      intro hr
      obtain ⟨_, hm, add⟩ := mem_addedUsers.mp hx
      obtain ⟨_, hn, rem⟩ := mem_removedUsers.mp hr
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
      exact apart j ((before _).mp hj).1 ((before _).mp hj).2 d ((before _).mp hd).1
        ((before _).mp hd).2 x add rem
    have stable : NoReadd N h := by
      intro j hj d hd _ x rem add
      exact disjoint x (mem_addedUsers.mpr ⟨_, List.mem_map_of_mem (inc d hd), add⟩)
        (mem_removedUsers.mpr ⟨_, List.mem_map_of_mem (inc j hj), rem⟩)
    have removed : removedUsers (h.sort.map N.msg) = removedUsers (xs.map N.msg) := by
      apply Finset.Subset.antisymm (removedUsers_mono incl)
      intro x hx
      obtain ⟨m, hm, rem⟩ := mem_removedUsers.mp hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hb, lt⟩ := (before _).mp hj
      have jmem : j ∈ h := same.symm ▸ Finset.mem_inter.mpr ⟨hb, seen j hb lt x rem⟩
      exact mem_removedUsers.mpr ⟨_, List.mem_map_of_mem ((Finset.mem_sort _).mpr jmem), rem⟩
    have tags : addedUsers (xs.map N.msg) ⊆ M := by
      apply addedUsers_mono
      intro m hm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
      exact N.mem_payload.mpr ⟨j, ((before _).mp hj).1, rfl⟩
    rw [src stable, retiredSlots.slots_pass M _ b
      (fun x hx hr ↦ disjoint x (addedUsers_mono incl hx) (removedUsers_mono incl hr))
      ((addedUsers_mono incl).trans tags), retiredSlots.slots_pass M _ b disjoint tags, removed]
    exact Expansion.iterate _ _ (Finset.card_le_card (incoming_mono b incl))

end Proofs.BeeKEM.Security

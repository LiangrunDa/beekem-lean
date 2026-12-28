module

public import Proofs.BeeKEM.Security.GeneralAccountSplice

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {N : Network U P} {K : Keys P} {ops : Nat → Action U P}
  {s all : View} {i : Nat} {xs ys : List Nat} {x : U} {ms : List (Message U P)}

def SeparateChanges (N : Network U P) (s : View) : Prop :=
  ∀ i ∈ s, N.isUpdate i = true → ∀ j ∈ s, j < i → ∀ d ∈ s, d < i →
    ∀ x, (N.msg j).Adds x → ¬ (N.msg d).Removes x

def SeesRemoval (N : Network U P) (x : U) (s : View) : Prop :=
  ∀ i ∈ s, N.isUpdate i = true → ∀ j ∈ s, j < i → (N.msg j).Removes x → j ∈ N.dag.past i

theorem SeparateChanges.subset (h : SeparateChanges N all) (sub : s ⊆ all) :
    SeparateChanges N s :=
  fun i hi up j hj lt d hd ↦ h i (sub hi) up j (sub hj) lt d (sub hd)

theorem SeparateChanges.retains (h : SeparateChanges N s) : RetainsNew N s :=
  fun i hi up j hj k hk jk ki ↦ h i hi up j hj (jk.trans ki) k hk ki

theorem SeparateChanges.of_no_adds (h : ∀ i ∈ s, (N.msg i).added = none) : SeparateChanges N s := by
  intro _ _ _ j hj _ _ _ _ x add
  have no := h j hj
  cases he : N.msg j <;> simp [he, Message.added, Message.Adds] at no add

theorem SeesRemoval.subset (h : SeesRemoval N x all) (sub : s ⊆ all) : SeesRemoval N x s :=
  fun i hi up j hj ↦ h i (sub hi) up j (sub hj)

theorem SeesRemoval.of_never_removed (never : ∀ i ∈ s, ¬ (N.msg i).Removes x) :
    SeesRemoval N x s := fun _ _ _ j hj _ rem ↦ (never j hj rem).elim

variable [DecidableEq U]

theorem pass_removed_absent (t : Tree U P) (rm : x ∈ removedUsers ms) (no : x ∉ addedUsers ms) :
    (Batch.pass t ms).key x = none := by
  have old {a : Tree U P} (live : (Batch.pass a ms).Member x) (out : x ∉ addedUsers ms) :
      a.Member x ∧ x ∉ removedUsers ms := by
    clear rm no
    induction ms generalizing a with
    | nil => exact ⟨live, by simp [removedUsers]⟩
    | cons m ms ih =>
      have step := ih (a := Batch.applyOne a m) live
        (fun h ↦ out (addedUsers_mono (fun _ hm ↦ List.mem_cons_of_mem m hm) h))
      obtain ⟨prev, rem⟩ := (Batch.one_member a m x).mp step.1
      refine ⟨prev.resolve_right (fun h ↦ out (mem_addedUsers.mpr ⟨_, List.mem_cons_self .., h⟩)), ?_⟩
      intro hx
      obtain ⟨b, hb, he⟩ := mem_removedUsers.mp hx
      rcases List.mem_cons.mp hb with rfl | hb
      · exact rem he
      · exact step.2 (mem_removedUsers.mpr ⟨_, hb, he⟩)
  by_contra live
  exact (old (a := t) (Option.ne_none_iff_exists'.mp live) no).2 rm

theorem SeparateChanges.prefix (h : SeparateChanges N (N.dag.batch s))
    (honest : N.Honest K ops all) (sub : s ⊆ all) (closed : N.dag.Closed s)
    (eq : (N.dag.batch s).sort = xs ++ i :: ys) (up : N.isUpdate i = true) :
    let M := addedUsers (N.payload s)
    let R := removedUsers (xs.map N.msg)
    let src := N.materialize (N.dag.past i)
    let dst := Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)
    Expansion (slots M N.initial (projectOut R src)) (slots M N.initial dst) ∧
      (∀ y ∈ R, dst.key y = none) ∧
      (∀ x, SeesRemoval N x (N.dag.batch s) → x ∈ R → src.key x = none) := by
  intro M R src dst
  let v := N.dag.past i \ N.dag.prior s
  let b := N.materialize (N.dag.prior s)
  obtain ⟨hi, _, before⟩ := sorted_prefix eq
  have mem := N.dag.batch_sub s hi
  have past := closed i mem
  have bar := (Barrier.split_of_nonempty N.dag (show s.Nonempty from ⟨_, mem⟩)).past closed
    (i := i) (by rwa [prior_diff_batch])
  have same : v = N.dag.batch s ∩ N.dag.past i := by
    ext j
    rw [← prior_diff_batch]
    simp only [v, Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun a ↦ ⟨⟨past a.1, a.2⟩, a.1⟩, fun a ↦ ⟨a.2, a.1.2⟩⟩
  have inc (j) (hj : j ∈ v) : j ∈ xs := by
    rw [same] at hj
    obtain ⟨hb, hp⟩ := Finset.mem_inter.mp hj
    exact (before _).mpr ⟨hb, N.dag.ranked hp⟩
  have incl (m) (hm : m ∈ v.sort.map N.msg) : m ∈ xs.map N.msg := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    exact List.mem_map_of_mem (inc _ ((Finset.mem_sort _).mp hj))
  have disjoint (x) (hx : x ∈ addedUsers (xs.map N.msg)) : x ∉ R := by
    intro hr
    obtain ⟨_, hm, add⟩ := mem_addedUsers.mp hx
    obtain ⟨_, hn, rem⟩ := mem_removedUsers.mp hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
    exact h _ hi up j ((before _).mp hj).1 ((before _).mp hj).2 d ((before _).mp hd).1
      ((before _).mp hd).2 x add rem
  have stable : NoReadd N v := by
    intro j hj d hd _ x rem add
    exact disjoint x (mem_addedUsers.mpr ⟨_, List.mem_map_of_mem (inc d hd), add⟩)
      (mem_removedUsers.mpr ⟨_, List.mem_map_of_mem (inc j hj), rem⟩)
  have red : skeleton N.initial src =
      skeleton N.initial (Batch.pass b (v.sort.map N.msg)) :=
    skeleton.materialize honest (past.trans sub) bar stable _
  have tags : addedUsers (xs.map N.msg) ⊆ M := by
    apply addedUsers_mono
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    exact N.mem_payload.mpr ⟨j, ((before _).mp hj).1, rfl⟩
  refine ⟨?_, fun y hy ↦ pass_removed_absent b hy (fun key ↦ disjoint _ key hy), ?_⟩
  · have small : R ∪ removedUsers (v.sort.map N.msg) = R :=
      Finset.union_eq_left.mpr (removedUsers_mono incl)
    have orig := congrArg (retiredSlots M R N.initial) red
    simp only [retiredSlots.skeleton_eq] at orig
    have out (x) (hx : x ∈ addedUsers (v.sort.map N.msg)) :
        x ∉ R ∪ removedUsers (v.sort.map N.msg) := by
      rw [small]
      exact disjoint x (addedUsers_mono incl hx)
    change Expansion _ (slots M N.initial (Batch.pass b (xs.map N.msg)))
    rw [projectOut.slots_eq, orig, retiredSlots.pass M R _ _ out ((addedUsers_mono incl).trans tags),
      small, retiredSlots.slots_pass M _ _ disjoint tags]
    exact Expansion.iterate _ _ (Finset.card_le_card (incoming_mono b incl))
  · intro x seen removed
    obtain ⟨_, hm, rem⟩ := mem_removedUsers.mp removed
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hb, lt⟩ := (before _).mp hj
    have jmem : j ∈ v := same.symm ▸ Finset.mem_inter.mpr ⟨hb, seen _ hi up _ hb lt rem⟩
    have erase : x ∈ removedUsers (v.sort.map N.msg) :=
      mem_removedUsers.mpr ⟨_, List.mem_map_of_mem ((Finset.mem_sort _).mpr jmem), rem⟩
    rw [← skeleton.key_none N.initial, red, skeleton.key_none]
    exact pass_removed_absent b erase (fun key ↦ disjoint _ (addedUsers_mono incl key) removed)

end Proofs.BeeKEM.Security

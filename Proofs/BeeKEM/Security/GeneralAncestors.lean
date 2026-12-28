module

public import Proofs.BeeKEM.Security.GeneralAudit

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {t a b : Tree U P} {w : List (Version P)}
  {u x y : U} {d : Nat} {ms : List (Message U P)}

def Together (u x : U) (d : Nat) : Tree U P → Prop
  | .empty | .tomb _ => False
  | .leaf z _ => u = z ∧ x = z
  | .node l r v =>
    (l.depth + 1 ≤ d ∧ (l.node r v).key u ≠ none ∧ (l.node r v).key x ≠ none) ∨
      Together u x d l ∨ Together u x d r

namespace Together

theorem live (h : Together u x d t) : t.key u ≠ none ∧ t.key x ≠ none := by
  induction t with
  | leaf => simp only [Tree.key]; simp_all [Together]
  | node a b w ia ib =>
    rcases h with h | h | h
    · exact h.2
    · obtain ⟨hu, hx⟩ := ia h
      simp [Tree.key, hu, hx]
    · obtain ⟨hu, hx⟩ := ib h
      simp [Tree.key, hu, hx]
  | _ => contradiction

theorem of_depth (hu : t.key u ≠ none) (hx : t.key x ≠ none) (le : t.depth ≤ d) :
    Together u x d t := by
  cases t with
  | leaf => simpa [Tree.key, Together] using And.intro hu hx
  | node => exact .inl ⟨le, hu, hx⟩
  | _ => exact (hu rfl).elim

theorem left (h : Together u x d (.node a b w)) (unique : (a.node b w).Unique)
    (hu : a.key u ≠ none) (lt : d ≤ a.depth) : Together u x d a := by
  rcases h with h | h | h
  · exact ((Nat.not_succ_le_self _) (h.1.trans lt)).elim
  · exact h
  · exact (h.live.1 ((unique.2.2 u).resolve_left hu)).elim

theorem right (h : Together u x d (.node a b w))
    (hu : a.key u = none) (lt : d ≤ a.depth) : Together u x d b := by
  rcases h with h | h | h
  · exact ((Nat.not_succ_le_self _) (h.1.trans lt)).elim
  · exact (h.live.1 hu).elim
  · exact h

@[simp] theorem grow (t : Tree U P) : Together u x d t.grow ↔ Together u x d t := by
  rw [Tree.grow]
  split
  · exact Iff.rfl
  constructor
  · rintro (h | h | h)
    · apply of_depth _ _ (le_trans (Nat.le_succ _) h.1)
      · simpa [Tree.key] using h.2.1
      · simpa [Tree.key] using h.2.2
    · exact h
    · exact (h.live.1 (Tree.key_vacant _ _)).elim
  · exact fun h ↦ .inr (.inl h)

theorem fill (t : Tree U P) (p : P.PK) (hu : u ≠ y) (hx : x ≠ y) :
    Together u x d (t.fill y p) ↔ Together u x d t := by
  induction t with
  | empty => simp [Tree.fill, Together, hu]
  | node a b w ia ib =>
    rw [Tree.fill]
    split_ifs <;> simp only [Together, Tree.depth_fill, Tree.key, Tree.key_fill_other _ _ hu,
      Tree.key_fill_other _ _ hx, ia, ib]
  | _ => exact Iff.rfl

theorem add (t : Tree U P) (p : P.PK) (hu : u ≠ y) (hx : x ≠ y) :
    Together u x d (t.addMember y p) ↔ Together u x d t := by
  rw [Tree.addMember, grow, fill _ _ hu hx, grow]

theorem remove (t : Tree U P) (hu : u ≠ y) (hx : x ≠ y) :
    Together u x d (t.removeMember y) ↔ Together u x d t := by
  induction t with
  | leaf z p =>
    rw [Tree.removeMember]
    split
    · rename_i he
      subst z
      simp [Together, hu]
    · exact Iff.rfl
  | node a b w ia ib =>
    rw [Tree.removeMember]
    split
    · exact Iff.rfl
    · simp only [Together, Tree.depth_remove, Tree.key, Tree.key_remove, hu, hx, ↓reduceIte, ia, ib]
  | _ => exact Iff.rfl

theorem of_remove (h : Together u x d (t.removeMember y)) : Together u x d t := by
  obtain ⟨hu, hx⟩ := h.live
  have ne (z : U) (live : (t.removeMember y).key z ≠ none) : z ≠ y := by
    rintro rfl
    simp [Tree.key_remove] at live
  exact (remove t (ne u hu) (ne x hx)).mp h

theorem mergeNode (a b : Tree U P) (w : List (Version P)) (ds : List P.PK)
    (new : Option (Version P)) :
    Together u x d (Tree.mergeNode a b w ds new) ↔ Together u x d (.node a b w) := by
  obtain ⟨z, eq⟩ := Tree.mergeNode_shape a b w ds new
  simp only [eq, Together, Tree.key]

@[simp] theorem splice (t : Tree U P) (y : U) (m : Patch P) (ds : List P.PK) :
    Together u x d (t.splice y m ds) ↔ Together u x d t := by
  induction t with
  | leaf => rw [Tree.splice]; split <;> exact Iff.rfl
  | node a b w ia ib =>
    simp only [Tree.splice]
    split_ifs <;> simp only [mergeNode, Together, Tree.depth_splice, Tree.key, Ne,
      Option.or_eq_none_iff, Tree.key_splice_none, ia, ib]
  | _ => exact Iff.rfl

@[simp] theorem swept (M : Finset U) (t : Tree U P) :
    Together u x d (sweep M t) ↔ Together u x d t := by
  induction t with
  | node a b w ia ib => simp only [sweep, Together, Tree.key, sweep.key, sweep.depth, ia, ib]
  | _ => exact Iff.rfl

@[simp] theorem finish (t : Tree U P) : Together u x d (Batch.finish t) ↔ Together u x d t := by
  match t with
  | .leaf y p =>
    constructor
    · intro h
      obtain ⟨hu, hx⟩ := h.live
      exact of_depth (by simpa using hu) (by simpa using hx) (Nat.zero_le _)
    · exact fun h ↦ .inr (.inl h)
  | .node _ _ [_] | .node _ _ [] | .node _ _ (_ :: _ :: _) | .tomb _ | .empty =>
    exact Iff.rfl

theorem of_one {m : Message U P} (h : Together u x d (Batch.applyOne t m))
    (hu : ¬ m.Adds u) (hx : ¬ m.Adds x) : Together u x d t := by
  cases m with
  | add y p =>
    rw [Batch.applyOne] at h
    split at h
    · exact (add t p hu hx).mp h
    · exact h
  | remove => exact of_remove h
  | update => exact (splice ..).mp h

theorem one (h : Together u x d t) {m : Message U P} (hu : ¬ m.Adds u) (hx : ¬ m.Adds x)
    (ru : ¬ m.Removes u) (rx : ¬ m.Removes x) : Together u x d (Batch.applyOne t m) := by
  cases m with
  | add y p =>
    rw [Batch.applyOne]
    split
    · exact (add t p hu hx).mpr h
    · exact h
  | remove => exact (remove t ru rx).mpr h
  | update => exact (splice ..).mpr h

theorem pass (h : Together u x d t) (hu : u ∉ addedUsers ms) (hx : x ∉ addedUsers ms)
    (ru : u ∉ removedUsers ms) (rx : x ∉ removedUsers ms) :
    Together u x d (Batch.pass t ms) := by
  induction ms generalizing t with
  | nil => exact h
  | cons m ms ih =>
    have sub : ∀ a ∈ ms, a ∈ m :: ms := fun _ hm ↦ List.mem_cons_of_mem m hm
    have mem : m ∈ m :: ms := List.mem_cons_self
    exact ih (h.one (fun e ↦ hu (mem_addedUsers.mpr ⟨_, mem, e⟩))
      (fun e ↦ hx (mem_addedUsers.mpr ⟨_, mem, e⟩))
      (fun e ↦ ru (mem_removedUsers.mpr ⟨_, mem, e⟩))
      (fun e ↦ rx (mem_removedUsers.mpr ⟨_, mem, e⟩)))
      (fun e ↦ hu (addedUsers_mono sub e)) (fun e ↦ hx (addedUsers_mono sub e))
      (fun e ↦ ru (removedUsers_mono sub e)) (fun e ↦ rx (removedUsers_mono sub e))

theorem of_pass (h : Together u x d (Batch.pass t ms))
    (hu : u ∉ addedUsers ms) (hx : x ∉ addedUsers ms) : Together u x d t := by
  induction ms generalizing t with
  | nil => exact h
  | cons m ms ih =>
    have sub : ∀ a ∈ ms, a ∈ m :: ms := fun _ hm ↦ List.mem_cons_of_mem m hm
    have mem : m ∈ m :: ms := List.mem_cons_self
    exact (ih (t := Batch.applyOne t m) h (fun e ↦ hu (addedUsers_mono sub e))
      (fun e ↦ hx (addedUsers_mono sub e))).of_one
      (fun e ↦ hu (mem_addedUsers.mpr ⟨_, mem, e⟩)) (fun e ↦ hx (mem_addedUsers.mpr ⟨_, mem, e⟩))

theorem of_reblank {ys : List U} (h : Together u x d (Batch.reblank t ys)) : Together u x d t := by
  induction ys generalizing t with
  | nil => exact h
  | cons y ys ih => exact of_remove (ih (t := t.removeMember y) h)

theorem of_reorder {ys : List U} (h : Together u x d (Batch.reorder t ys)) : Together u x d t := by
  induction ys generalizing t with
  | nil => exact h
  | cons y ys ih =>
    have prev := ih (t := Batch.reinsert t y) h
    unfold Batch.reinsert at prev
    split at prev
    · exact prev
    · exact (splice ..).mp prev

theorem of_merge (h : Together u x d (Batch.merge t ms))
    (hu : u ∉ addedUsers ms) (hx : x ∉ addedUsers ms) : Together u x d t :=
  ((finish _).mp h).of_reblank.of_reorder.of_pass hu hx

variable {N : Network U P} {K : Keys P} {ops : Nat → Action U P} {s all v : View}

theorem of_barrier (h : Together u x d (N.materialize s))
    (honest : N.Honest K ops all) (sub : s ⊆ all) (bar : Barrier N.dag v s)
    (old : ∀ i ∈ s \ v, ¬ (N.msg i).Adds u ∧ ¬ (N.msg i).Adds x) :
    Together u x d (N.materialize v) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : s = v
    · exact eq ▸ h
    have hs : s.Nonempty := (Finset.sdiff_nonempty.mpr
      (show ¬ s ⊆ v from fun le ↦ eq (Finset.Subset.antisymm le bar.sub))).mono Finset.sdiff_subset
    have lt := N.dag.prior_lt hs
    apply ih _ lt _ (lt.1.trans sub) (bar.restrict (bar.le_prior eq) lt.1)
      (fun i hi ↦ old _ (Finset.sdiff_subset_sdiff_left v lt.1 hi))
    have out (m : Message U P) (hm : m ∈ N.payload s) : ¬ m.Adds u ∧ ¬ m.Adds x := by
      obtain ⟨i, hi, rfl⟩ := N.mem_payload.mp hm
      exact old _ (bar.batch_sub eq hi)
    by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
    · obtain ⟨i, hi, he⟩ := event
      have mem : i ∈ N.dag.batch s := by rw [he, N.dag.batch_event]; simp
      obtain ⟨hu, hx⟩ := old i (bar.batch_sub eq mem)
      obtain ⟨act, send⟩ := honest _ (sub hi)
      rw [he, Network.at_event, send, Action.apply_send,
        ← Action.applyOne_send (materialize_fits _ _).perfect act, ← send] at h
      rw [he, N.dag.prior_event]
      exact h.of_one hu hx
    have fork : N.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
    rw [Network.at_fork fork] at h
    apply h.of_merge
    · intro e
      obtain ⟨m, hm, add⟩ := mem_addedUsers.mp e
      exact (out m hm).1 add
    · intro e
      obtain ⟨m, hm, add⟩ := mem_addedUsers.mp e
      exact (out m hm).2 add

theorem to_prefix {i : Nat} {xs ys : List Nat}
    (h : Together u x d (N.materialize (N.dag.past i)))
    (honest : N.Honest K ops all) (sub : s ⊆ all) (closed : N.dag.Closed s)
    (eq : (N.dag.batch s).sort = xs ++ i :: ys) (up : N.isUpdate i = true)
    (hu : u ∉ addedUsers (xs.map N.msg)) (hx : x ∉ addedUsers (xs.map N.msg))
    (active : (Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)).key u ≠ none)
    (seen : SeesRemoval N x (N.dag.batch s)) :
    Together u x d (Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)) := by
  obtain ⟨hi, _, before⟩ := sorted_prefix eq
  have mem := N.dag.batch_sub s hi
  have past := closed i mem
  have bar := (Barrier.split_of_nonempty N.dag (show s.Nonempty from ⟨_, mem⟩)).past closed
    (i := i) (by rwa [prior_diff_batch])
  have old (j : Nat) (hj : j ∈ N.dag.past i \ N.dag.prior s) :
      ¬ (N.msg j).Adds u ∧ ¬ (N.msg j).Adds x := by
    obtain ⟨jp, out⟩ := Finset.mem_sdiff.mp hj
    have jb : j ∈ N.dag.batch s := by
      rw [← prior_diff_batch]
      exact Finset.mem_sdiff.mpr ⟨past jp, out⟩
    have ins := List.mem_map_of_mem (f := N.msg) ((before j).mpr ⟨jb, N.dag.ranked jp⟩)
    exact ⟨fun e ↦ hu (mem_addedUsers.mpr ⟨_, ins, e⟩), fun e ↦ hx (mem_addedUsers.mpr ⟨_, ins, e⟩)⟩
  apply (h.of_barrier honest (past.trans sub) bar old).pass hu hx
  · exact fun rm ↦ active (pass_removed_absent _ rm hu)
  intro rm
  obtain ⟨m, hm, rem⟩ := mem_removedUsers.mp rm
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  obtain ⟨jb, lt⟩ := (before j).mp hj
  have jp := seen i hi up j jb lt rem
  apply h.live.2
  apply absent_after_removal honest (past.trans sub) jp rem
  intro k hk jk
  exact (old k (Finset.mem_sdiff.mpr ⟨hk, fun prev ↦
    jk.not_gt (N.dag.ranked (N.dag.before_batch prev jb))⟩)).2

end Together
end Proofs.BeeKEM.Security

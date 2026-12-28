module

public import Proofs.BeeKEMVariants.Common.Recovery

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Boundary

variable {d : DAG} {s t b p : View} {i j k : Nat}

structure Prefix (d : DAG) (s b : View) : Prop where
  sub : b ⊆ s
  before : ∀ i ∈ b, ∀ j ∈ s, j ∉ b → i ∈ d.past j

theorem Prefix.full (d : DAG) (s : View) : Prefix d s s :=
  ⟨Finset.Subset.refl _, fun _ _ _ h n ↦ (n h).elim⟩

theorem Prefix.empty (d : DAG) (s : View) : Prefix d s ∅ :=
  ⟨Finset.empty_subset _, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

theorem Prefix.restrict (h : Prefix d s b) (sub : t ⊆ s) (le : b ⊆ t) : Prefix d t b :=
  ⟨le, fun a ha z hz ↦ h.before a ha z (sub hz)⟩

theorem Prefix.card_iff (h : Prefix d s b) (sub : p ⊆ s) (hc : d.Closed p) :
    b.card ≤ p.card ↔ b ⊆ p := by
  refine ⟨fun le ↦ ?_, Finset.card_le_card⟩
  by_contra missing
  obtain ⟨a, ha, out⟩ := Finset.not_subset.mp missing
  have ss : p ⊂ b := by
    refine ⟨?_, missing⟩
    intro z hz
    by_contra bad
    exact out (hc z hz (h.before a ha z (sub hz) bad))
  exact (Finset.card_lt_card ss).not_ge le

theorem Prefix.left (h : Prefix d s b) (ne : b ≠ s) :
    ∃ k ∈ d.cuts s, b = s.filter (· < k) := by
  have strict : b ⊂ s := ⟨h.sub, fun le ↦ ne (Finset.Subset.antisymm h.sub le)⟩
  obtain ⟨j, hj, out⟩ := Finset.exists_of_ssubset strict
  have poss : (s \ b).Nonempty := ⟨j, Finset.mem_sdiff.mpr ⟨hj, out⟩⟩
  let k := (s \ b).min' poss
  have km := Finset.mem_sdiff.mp ((s \ b).min'_mem poss)
  have eq : b = s.filter (· < k) := by
    ext a
    rw [Finset.mem_filter]
    refine ⟨fun ha ↦ ⟨h.sub ha, d.ranked (h.before a ha k km.1 km.2)⟩, ?_⟩
    rintro ⟨mem, lt⟩
    by_contra outside
    exact lt.not_ge (Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨mem, outside⟩))
  refine ⟨k, Finset.mem_filter.mpr ⟨km.1, ?_⟩, eq⟩
  intro a ha z hz lt ge
  apply h.before a (eq.symm ▸ Finset.mem_filter.mpr ⟨ha, lt⟩) z hz
  intro inside
  rw [eq] at inside
  exact ge.not_gt (Finset.mem_filter.mp inside).2

theorem prefix_of_cut (h : k ∈ d.cuts s) : Prefix d s (s.filter (· < k)) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro a ha z hz out
  obtain ⟨mem, lt⟩ := Finset.mem_filter.mp ha
  exact (Finset.mem_filter.mp h).2 a mem z hz lt
    (le_of_not_gt fun bad ↦ out (Finset.mem_filter.mpr ⟨hz, bad⟩))

theorem prefix_prior (hs : s.Nonempty) : Prefix d s (d.prior s) :=
  prefix_of_cut (d.cut_mem hs)

theorem Prefix.le_prior (h : Prefix d s b) (ne : b ≠ s) : b ⊆ d.prior s := by
  obtain ⟨k, hk, rfl⟩ := h.left ne
  have hs : s.Nonempty := ⟨k, (Finset.mem_filter.mp hk).1⟩
  have le : k ≤ d.cut s := by
    rw [DAG.cut, dite_eq_left hs]
    exact Finset.le_max' _ _ hk
  exact fun _ ha ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.trans_le le⟩

theorem prefix_insert (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s) :
    Prefix d (insert i s) b ↔
      b = insert i s ∨ Prefix d s b ∧ b.card ≤ (d.past i).card := by
  constructor
  · intro h
    by_cases mem : i ∈ b
    · left
      refine Finset.Subset.antisymm h.sub ?_
      intro j hj
      by_contra out
      have old := (Finset.mem_insert.mp hj).resolve_left (fun eq ↦ out (eq.symm ▸ mem))
      exact hi (hc j old (h.before i mem j hj out))
    · have pre := h.restrict (Finset.subset_insert i s) (b := b)
        (fun _ hj ↦ (Finset.mem_insert.mp (h.sub hj)).resolve_left
          (fun eq ↦ mem (eq ▸ hj)))
      exact .inr ⟨pre, Finset.card_le_card
        (fun j hj ↦ h.before j hj _ (Finset.mem_insert_self _ _) mem)⟩
  · rintro (rfl | ⟨pre, le⟩)
    · exact Prefix.full _ _
    · refine ⟨pre.sub.trans (Finset.subset_insert _ _), ?_⟩
      intro a ha z hz out
      rcases Finset.mem_insert.mp hz with rfl | old
      · exact (pre.card_iff ready (d.past_closed _)).mp le ha
      · exact pre.before a ha z old out

def lengths (d : DAG) (s : View) : View :=
  insert s.card ((d.cuts s).image fun k ↦ (s.filter (· < k)).card)

theorem mem_lengths :
    k ∈ lengths d s ↔ ∃ b, Prefix d s b ∧ b.card = k := by
  rw [lengths, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨_, Prefix.full _ _, rfl⟩
    · exact ⟨_, prefix_of_cut hj, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    by_cases same : b = s
    · exact .inl (congrArg Finset.card same)
    obtain ⟨j, hj, eq⟩ := hb.left same
    exact .inr ⟨j, hj, congrArg Finset.card eq.symm⟩

@[simp] theorem zero_mem_lengths (d : DAG) (s : View) : 0 ∈ lengths d s :=
  mem_lengths.mpr ⟨_, Prefix.empty _ _, rfl⟩

@[simp] theorem card_mem_lengths (d : DAG) (s : View) : s.card ∈ lengths d s :=
  Finset.mem_insert_self _ _

def trim (ks : View) (p : Nat) : View := ks.filter (· ≤ p)

theorem lengths_insert (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s) :
    lengths d (insert i s) =
      insert (s.card + 1) (trim (lengths d s) (d.past i).card) := by
  ext k
  rw [Finset.mem_insert, trim, Finset.mem_filter, mem_lengths, mem_lengths]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases (prefix_insert hc hi ready).mp hb with rfl | ⟨h, le⟩
    · exact .inl (Finset.card_insert_of_notMem hi)
    · exact .inr ⟨⟨_, h, rfl⟩, le⟩
  · rintro (rfl | ⟨⟨b, hb, rfl⟩, le⟩)
    · exact ⟨_, Prefix.full _ _, Finset.card_insert_of_notMem hi⟩
    · exact ⟨_, (prefix_insert hc hi ready).mpr (.inr ⟨hb, le⟩), rfl⟩

theorem old_prior (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s) :
    Prefix d s (d.prior (insert i s)) ∧
      (d.prior (insert i s)).card ≤ (d.past i).card := by
  have ne : (insert i s).Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
  exact ((prefix_insert hc hi ready).mp (prefix_prior ne)).resolve_left
    (ne_of_lt (d.prior_lt ne))

def pivot (ks : View) (p : Nat) : Nat := (trim ks p).sup id

theorem pivot_eq (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s) :
    pivot (lengths d s) (d.past i).card = (d.prior (insert i s)).card := by
  have old := old_prior hc hi ready
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    obtain ⟨ok, le⟩ := Finset.mem_filter.mp hk
    obtain ⟨b, hb, rfl⟩ := mem_lengths.mp ok
    have later := (prefix_insert hc hi ready).mpr (.inr ⟨hb, le⟩)
    have different : b ≠ insert i s := fun eq ↦ hi
      (hb.sub (eq.symm ▸ Finset.mem_insert_self i s))
    exact Finset.card_le_card (later.le_prior different)
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
      ⟨mem_lengths.mpr ⟨_, old.1, rfl⟩, old.2⟩)

variable {U : Type} {x : U} {v : Nat → Event U}

def Adds (v : Nat → Event U) (s : View) (x : U) : Prop :=
  ∃ j ∈ s, v j = .join x

def Drops (v : Nat → Event U) (s : View) (x : U) : Prop :=
  ∃ j ∈ s, ∃ a, v j = .remove a x

theorem adds_union : Adds v (s ∪ t) x ↔ Adds v s x ∨ Adds v t x := by
  simp only [Adds, Finset.mem_union, or_and_right, exists_or]

theorem drops_union : Drops v (s ∪ t) x ↔ Drops v s x ∨ Drops v t x := by
  simp only [Drops, Finset.mem_union, or_and_right, exists_or]

theorem adds_insert : Adds v (insert i s) x ↔ v i = .join x ∨ Adds v s x := by
  simp [Adds]

theorem drops_insert :
    Drops v (insert i s) x ↔ (∃ a, v i = .remove a x) ∨ Drops v s x := by
  simp [Drops]

theorem batch_sdiff (d : DAG) (s : View) : d.batch s = s \ d.prior s := by
  ext j
  by_cases hj : j ∈ s <;> simp [DAG.batch, DAG.prior, hj]

theorem member_step (hs : s.Nonempty) :
    Member d v s x ↔
      (Member d v (d.prior s) x ∨ Adds v (s \ d.prior s) x) ∧
        ¬ Drops v (s \ d.prior s) x := by
  conv_lhs => rw [Member, dite_eq_left hs, batch_sdiff]
  rfl

theorem member_suffix (pre : Prefix d s b) (keep : ¬ Drops v (s \ b) x) :
    Member d v s x ↔ Member d v b x ∨ Adds v (s \ b) x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : b = s
    · subst b
      simp [Adds]
    have le := pre.le_prior eq
    have nonempty : s.Nonempty := by
      by_contra empty
      have sub : s ⊆ b := fun j hj ↦ (empty ⟨j, hj⟩).elim
      exact eq (Finset.Subset.antisymm pre.sub sub)
    have lt := d.prior_lt nonempty
    have parts := Finset.sdiff_union_sdiff_cancel lt.1 le
    rw [← parts, drops_union, not_or] at keep
    have smaller := ih _ lt (pre.restrict lt.1 le) keep.2
    rw [member_step nonempty, smaller, ← parts, adds_union, and_iff_left keep.1]
    exact or_assoc.trans (or_congr Iff.rfl or_comm)

theorem member_insert (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s) :
    Member d v (insert i s) x ↔
      (Member d v s x ∨ v i = .join x) ∧
        ¬ Drops v (s \ d.prior (insert i s)) x ∧ ¬ ∃ a, v i = .remove a x := by
  have ne : (insert i s).Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
  have pre := (old_prior hc hi ready).1
  have out : i ∉ d.prior (insert i s) := fun mem ↦ hi (pre.sub mem)
  rw [member_step ne, Finset.insert_sdiff_of_notMem s out, adds_insert, drops_insert, not_or]
  by_cases gone : Drops v (s \ d.prior (insert i s)) x
  · simp [gone]
  · rw [member_suffix pre gone]
    simp only [gone, not_false_eq_true, and_true, true_and]
    exact and_congr ((or_congr Iff.rfl or_comm).trans or_assoc.symm) Iff.rfl

structure Topo (d : DAG) (s : View) (xs : List Nat) : Prop where
  listed : xs.toFinset = s
  nodup : xs.Nodup
  order : xs.Pairwise (fun a z ↦ z ∉ d.past a)

variable {xs : List Nat}

theorem Topo.sorted (d : DAG) (s : View) : Topo d s s.sort := by
  refine ⟨Finset.sort_toFinset _ _, Finset.sort_nodup _ _, ?_⟩
  exact s.sortedLT_sort.pairwise.imp fun lt back ↦ lt.not_gt (d.ranked back)

theorem Topo.push (t : Topo d s xs) (hc : d.Closed s) (hi : i ∉ s) :
    Topo d (insert i s) (xs ++ [i]) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [t.listed]
  · have out : i ∉ xs := fun mem ↦ hi (t.listed ▸ List.mem_toFinset.mpr mem)
    simp [List.nodup_append, t.nodup]
    exact fun _ ha e ↦ out (e ▸ ha)
  · refine List.pairwise_append.mpr ⟨t.order, by simp, ?_⟩
    intro a ha z hz
    obtain rfl := List.mem_singleton.mp hz
    exact fun bad ↦ hi (hc a (t.listed ▸ List.mem_toFinset.mpr ha) bad)

theorem Topo.closed_take (t : Topo d s xs) (hc : d.Closed s) (k : Nat) :
    d.Closed (xs.take k).toFinset := by
  intro a ha z hz
  have left := List.mem_toFinset.mp ha
  have m : a ∈ s := t.listed ▸ List.mem_toFinset.mpr (List.mem_of_mem_take left)
  have old := hc a m hz
  rw [← t.listed, List.mem_toFinset, ← List.take_append_drop k xs, List.mem_append] at old
  exact List.mem_toFinset.mpr
    (old.resolve_right fun r ↦ t.order.rel_of_mem_take_of_mem_drop left r hz)

theorem Topo.take_eq (t : Topo d s xs) (hc : d.Closed s) (pre : Prefix d s b) :
    (xs.take b.card).toFinset = b := by
  have sub : (xs.take b.card).toFinset ⊆ s := by
    intro a ha
    rw [← t.listed, List.mem_toFinset]
    exact List.mem_of_mem_take (List.mem_toFinset.mp ha)
  have le := Finset.card_le_card pre.sub
  rw [← t.listed, List.toFinset_card_of_nodup t.nodup] at le
  have take : (xs.take b.card).Nodup := t.nodup.take
  have eq := (List.toFinset_card_of_nodup take).trans
    ((List.length_take).trans (min_eq_left le))
  exact (Finset.eq_of_subset_of_card_le
    ((pre.card_iff sub (t.closed_take hc _)).mp eq.ge) eq.le).symm

theorem Topo.drop_eq (t : Topo d s xs) (hc : d.Closed s) (pre : Prefix d s b) :
    (xs.drop b.card).toFinset = s \ b := by
  have disj := List.disjoint_left.mp (List.disjoint_take_drop t.nodup (le_refl b.card))
  ext a
  have mem : a ∈ b ↔ a ∈ xs.take b.card := by rw [← List.mem_toFinset, t.take_eq hc pre]
  rw [Finset.mem_sdiff, mem, ← t.listed, List.mem_toFinset, List.mem_toFinset]
  constructor
  · exact fun mem ↦ ⟨List.mem_of_mem_drop mem, fun left ↦ disj left mem⟩
  · rintro ⟨old, out⟩
    rw [← List.take_append_drop b.card xs, List.mem_append] at old
    exact old.resolve_left out

theorem Topo.structural (t : Topo d s xs) (v : Nat → Event U) :
    Topo (structuralDAG d v) (structuralView v s) (xs.filter fun i ↦ (v i).structural) := by
  constructor
  · ext j
    simp [structuralView, ← t.listed]
  · exact t.nodup.filter _
  · exact (t.order.filter _).imp fun ha hb ↦ ha (Finset.mem_filter.mp hb).1

def target : Event U → Option U
  | .remove _ x => some x
  | _ => none

theorem target_eq {a : Event U} : target a = some x ↔ ∃ y, a = .remove y x := by
  cases a <;> simp [target]

section LastRemoval

variable [DecidableEq U]

def lastDrop (v : Nat → Event U) (xs : List Nat) (x : U) : Nat :=
  ((Finset.range xs.length).filter fun j ↦
    (xs[j]?).bind (fun a ↦ target (v a)) = some x).sup Nat.succ

theorem lastDrop_le :
    lastDrop v xs x ≤ k ↔ ¬ Drops v (xs.drop k).toFinset x := by
  rw [lastDrop, Finset.sup_le_iff]
  constructor
  · rintro le ⟨a, ha, rm⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp ha)
    rw [List.getElem?_drop] at hj
    have lt := (List.getElem?_eq_some_iff.mp hj).choose
    have pos := le (k+j) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,
      Option.bind_eq_some_iff.mpr ⟨a, hj, target_eq.mpr rm⟩⟩)
    omega
  · intro no j hj
    by_contra! bad
    obtain ⟨a, ha, rm⟩ := Option.bind_eq_some_iff.mp (Finset.mem_filter.mp hj).2
    apply no
    refine ⟨a, List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨j-k, ?_⟩), target_eq.mp rm⟩
    rwa [List.getElem?_drop, Nat.add_sub_of_le (by omega)]

theorem lastDrop_snoc :
    lastDrop v (xs ++ [i]) x =
      if target (v i) = some x then xs.length + 1 else lastDrop v xs x := by
  apply eq_of_forall_ge_iff
  intro k
  rw [lastDrop_le]
  by_cases lo : k ≤ xs.length
  · rw [List.drop_append_of_le_length lo, List.toFinset_append, drops_union]
    split
    · rename_i hit
      have rm : Drops v [i].toFinset x := ⟨i, by simp, target_eq.mp hit⟩
      exact iff_of_false (fun bad ↦ bad (.inr rm)) (Nat.lt_succ_of_le lo).not_ge
    · rename_i miss
      have no : ¬ Drops v [i].toFinset x := by simpa [Drops, target_eq] using miss
      rw [lastDrop_le, or_iff_left no]
  · have len : (xs ++ [i]).length ≤ k := by simp; omega
    rw [List.drop_eq_nil_of_le len]
    split
    · simp [Drops]; omega
    · rw [lastDrop_le, List.drop_eq_nil_of_le (le_of_not_ge lo)]

theorem member_increment (t : Topo d s xs) (hc : d.Closed s) (hi : i ∉ s)
    (ready : d.past i ⊆ s) :
    Member d v (insert i s) x ↔
      (Member d v s x ∨ v i = .join x) ∧
      lastDrop v xs x ≤ pivot (lengths d s) (d.past i).card ∧
      target (v i) ≠ some x := by
  rw [member_insert hc hi ready, pivot_eq hc hi ready, lastDrop_le,
    t.drop_eq hc (old_prior hc hi ready).1, ne_eq, target_eq]

end LastRemoval

def structuralOrder (v : Nat → Event U) (xs : List Nat) : List Nat :=
  xs.filter fun i ↦ (v i).structural

def stack (d : DAG) (v : Nat → Event U) (s : View) : View :=
  lengths (structuralDAG d v) (structuralView v s)

theorem structural_closed (hc : d.Closed s) (v : Nat → Event U) :
    (structuralDAG d v).Closed (structuralView v s) := by
  intro a ha z hz
  exact Finset.mem_filter.mpr
    ⟨hc a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hz).1,
      (Finset.mem_filter.mp hz).2⟩

theorem structural_ready (v : Nat → Event U) (ready : d.past i ⊆ s) :
    (structuralDAG d v).past i ⊆ structuralView v s :=
  fun _ hz ↦ Finset.mem_filter.mpr
    ⟨ready (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩

theorem structural_out (v : Nat → Event U) (hi : i ∉ s) : i ∉ structuralView v s :=
  fun mem ↦ hi (Finset.mem_filter.mp mem).1

theorem structural_insert : structuralView v (insert i s) =
    if (v i).structural then insert i (structuralView v s) else structuralView v s := by
  rw [structuralView, Finset.filter_insert]
  rfl

@[simp] theorem stack_empty (d : DAG) (v : Nat → Event U) : stack d v ∅ = {0} := by
  simp [stack, lengths, DAG.cuts, structuralView]

theorem stack_insert (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s) :
    stack d v (insert i s) =
      if (v i).structural then
        insert ((structuralView v s).card + 1)
          (trim (stack d v s) (structuralView v (d.past i)).card)
      else stack d v s := by
  unfold stack
  rw [structural_insert]
  split
  · exact lengths_insert (structural_closed hc v) (structural_out v hi) (structural_ready v ready)
  · rfl

variable [DecidableEq U]

theorem lastDrop_structural (t : Topo d s xs) :
    lastDrop v (structuralOrder v (xs ++ [i])) x =
      if target (v i) = some x then (structuralView v s).card + 1
      else lastDrop v (structuralOrder v xs) x := by
  by_cases real : (v i).structural = true
  · have size : (structuralOrder v xs).length = (structuralView v s).card := by
      exact (List.toFinset_card_of_nodup (t.structural v).nodup).symm.trans
        (congrArg Finset.card (t.structural v).listed)
    have eq : structuralOrder v (xs ++ [i]) = structuralOrder v xs ++ [i] := by
      simp [structuralOrder, real]
    rw [eq, lastDrop_snoc, size]
  · have eq : target (v i) = none := by
      cases ev : v i <;> simp_all [Event.structural, target]
    simp [eq, structuralOrder, real]

theorem active_increment (t : Topo d s xs) (hc : d.Closed s) (hi : i ∉ s)
    (ready : d.past i ⊆ s) :
    Active d v (insert i s) x ↔
      if (v i).structural then
        (Active d v s x ∨ v i = .join x) ∧
        lastDrop v (structuralOrder v xs) x ≤
          pivot (stack d v s) (structuralView v (d.past i)).card ∧
        target (v i) ≠ some x
      else Active d v s x := by
  unfold Active
  rw [structural_insert]
  split
  · exact member_increment (v := v) (t.structural v) (structural_closed hc v)
      (structural_out v hi) (structural_ready v ready)
  · rfl

end Proofs.BeeKEM.Variants.C1.Boundary

module

public import Proofs.BeeKEMVariants.D1.Protocol.Roster

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Threshold

open Boundary

variable {d : DAG} {s p b c : View} {i j k : Nat}
  {U : Type} {v : Nat → Event U} {x y : U}

theorem nested (hb : Prefix d s b) (hc : Prefix d s c) (le : b.card ≤ c.card) : b ⊆ c := by
  by_contra miss
  obtain ⟨a, ha, na⟩ := Finset.not_subset.mp miss
  have back : c ⊆ b := by
    intro z hz
    by_contra nz
    exact (d.ranked (hb.before a ha z (hc.sub hz) nz)).not_gt
      (d.ranked (hc.before z hz a (hb.sub ha) na))
  exact le.not_gt (Finset.card_lt_card ⟨back, miss⟩)

theorem extend (outer : Prefix d s b) (inner : Prefix d b c) : Prefix d s c := by
  refine ⟨inner.sub.trans outer.sub, ?_⟩
  intro a ha z hz out
  by_cases mem : z ∈ b
  · exact inner.before a ha z mem out
  · exact outer.before a (inner.sub ha) z hz mem

variable [DecidableEq U]

def removals (v : Nat → Event U) (s : View) (x : U) : View :=
  s.filter fun j ↦ target (v j) = some x

theorem removals_mono (sub : p ⊆ s) : removals v p x ⊆ removals v s x :=
  fun _ h ↦ Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩

theorem covers_iff :
    removals v s x ⊆ b ↔ ¬ Drops v (s \ b) x := by
  constructor
  · rintro sub ⟨a, ha, gone⟩
    obtain ⟨mem, out⟩ := Finset.mem_sdiff.mp ha
    exact out (sub (Finset.mem_filter.mpr ⟨mem, target_eq.mpr gone⟩))
  · intro keep a ha
    obtain ⟨mem, gone⟩ := Finset.mem_filter.mp ha
    exact by_contra fun out ↦
      keep ⟨a, Finset.mem_sdiff.mpr ⟨mem, out⟩, target_eq.mp gone⟩

def candidates (d : DAG) (v : Nat → Event U) (s : View) (x : U) : View :=
  insert s.card (((d.cuts s).filter fun k ↦ removals v s x ⊆ s.filter (· < k)).image
      fun k ↦ (s.filter (· < k)).card)

theorem mem_candidates :
    k ∈ candidates d v s x ↔
      ∃ b, Prefix d s b ∧ removals v s x ⊆ b ∧ b.card = k := by
  rw [candidates, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨s, Prefix.full _ _, Finset.filter_subset _ _, rfl⟩
    obtain ⟨cut, cover⟩ := Finset.mem_filter.mp ha
    exact ⟨_, prefix_of_cut cut, cover, rfl⟩
  · rintro ⟨b, hb, cover, rfl⟩
    by_cases full : b = s
    · exact .inl (congrArg Finset.card full)
    obtain ⟨a, cut, eq⟩ := hb.left full
    subst b
    exact .inr ⟨a, Finset.mem_filter.mpr ⟨cut, cover⟩, rfl⟩

def earliest (d : DAG) (v : Nat → Event U) (s : View) (x : U) : Nat :=
  (candidates d v s x).min' ⟨s.card, Finset.mem_insert_self ..⟩

theorem witness (d : DAG) (v : Nat → Event U) (s : View) (x : U) :
    ∃ b, Prefix d s b ∧ removals v s x ⊆ b ∧ b.card = earliest d v s x :=
  mem_candidates.mp (Finset.min'_mem _ _)

theorem minimal (hb : Prefix d s b) (cover : removals v s x ⊆ b) :
    earliest d v s x ≤ b.card :=
  Finset.min'_le _ _ (mem_candidates.mpr ⟨b, hb, cover, rfl⟩)

theorem earliest_le (d : DAG) (v : Nat → Event U) (s : View) (x : U) :
    earliest d v s x ≤ s.card :=
  minimal (Prefix.full _ _) (Finset.filter_subset _ _)

theorem earliest_mem (d : DAG) (v : Nat → Event U) (s : View) (x : U) :
    earliest d v s x ∈ lengths d s := by
  obtain ⟨b, pre, _, size⟩ := witness d v s x
  exact mem_lengths.mpr ⟨b, pre, size⟩

theorem local_eq (sub : p ⊆ s) (closed : d.Closed p) (ok : earliest d v s x ≤ p.card) :
    earliest d v s x = earliest d v p x ∧ removals v s x = removals v p x := by
  obtain ⟨b, hb, cover, size⟩ := witness d v s x
  have bp := (hb.card_iff sub closed).mp (size.trans_le ok)
  have same : removals v s x = removals v p x := by
    refine Finset.Subset.antisymm ?_ (removals_mono sub)
    exact fun _ hj ↦ Finset.mem_filter.mpr ⟨bp (cover hj), (Finset.mem_filter.mp hj).2⟩
  have inner := hb.restrict sub bp
  have le : earliest d v p x ≤ b.card := minimal inner (same ▸ cover)
  obtain ⟨c, hc, small, eq⟩ := witness d v p x
  have cb := nested hc inner (eq.trans_le le)
  have lift := extend hb (hc.restrict bp cb)
  exact ⟨le_antisymm ((minimal lift (same.symm ▸ small)).trans_eq eq) (le.trans_eq size), same⟩

theorem test_iff (sub : p ⊆ s) (closed : d.Closed p) :
    earliest d v s x ≤ p.card ↔
      (removals v s x).card = (removals v p x).card ∧
        earliest d v p x ∈ lengths d s := by
  constructor
  · intro ok
    obtain ⟨eq, same⟩ := local_eq sub closed ok
    exact ⟨congrArg Finset.card same, eq ▸ earliest_mem d v s x⟩
  · rintro ⟨count, test⟩
    have same := Finset.eq_of_subset_of_card_le (removals_mono sub) count.le
    obtain ⟨b, hb, size⟩ := mem_lengths.mp test
    have le := size.trans_le (earliest_le d v p x)
    have bp := (hb.card_iff sub closed).mp le
    obtain ⟨c, hc, cover, eq⟩ := witness d v p x
    have cb := nested hc (hb.restrict sub bp) (le_of_eq (eq.trans size.symm))
    exact (minimal hb (same ▸ cover.trans cb)).trans le

theorem inactive_at_cut (pre : Prefix d s b) (size : b.card = earliest d v s x) :
    ¬ Member d v b x := by
  intro active
  obtain ⟨c, hc, cover, eq⟩ := witness d v s x
  have cb := nested hc pre (le_of_eq (eq.trans size.symm))
  have ne : b.Nonempty := by
    by_contra empty
    rw [Member, dite_eq_right empty] at active
    exact active
  have inner := covers_iff.mpr ((member_step ne).mp active).2
  have strict : removals v s x ⊆ d.prior b := by
    intro j hj
    exact inner (Finset.mem_filter.mpr ⟨cb (cover hj), (Finset.mem_filter.mp hj).2⟩)
  exact (Finset.card_lt_card (d.prior_lt ne)).not_ge
    (size.trans_le (minimal (extend pre (prefix_prior ne)) strict))

theorem member_after (pre : Prefix d s b) (size : b.card = earliest d v s x) :
    Member d v s x ↔ Adds v (s \ b) x := by
  obtain ⟨c, hc, cover, eq⟩ := witness d v s x
  have cb := nested hc pre (le_of_eq (eq.trans size.symm))
  rw [member_suffix pre (covers_iff.mp (cover.trans cb)), or_iff_right (inactive_at_cut pre size)]

theorem removal_count (hi : i ∉ s) :
    (removals v (insert i s) x).card =
      if target (v i) = some x then (removals v s x).card + 1 else (removals v s x).card := by
  have out : i ∉ removals v s x := fun hit ↦ hi (Finset.mem_filter.mp hit).1
  unfold removals at *
  rw [Finset.filter_insert]
  split
  · exact Finset.card_insert_of_notMem out
  · rfl

def activations (v : Nat → Event U) (s : View) (x : U) : View :=
  s.filter fun j ↦ Policy.joined x (v j)

theorem activation_count (hi : i ∉ s) :
    (activations v (insert i s) x).card =
      if Policy.joined x (v i) then (activations v s x).card + 1 else (activations v s x).card := by
  have out : i ∉ activations v s x := fun hit ↦ hi (Finset.mem_filter.mp hit).1
  unfold activations at *
  rw [Finset.filter_insert]
  split
  · exact Finset.card_insert_of_notMem out
  · rfl

theorem earliest_insert (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s) :
    earliest d v (insert i s) x =
      if target (v i) = some x ∨ (d.past i).card < earliest d v s x
      then s.card + 1 else earliest d v s x := by
  have full := Finset.card_insert_of_notMem hi
  have cases : earliest d v (insert i s) x = s.card + 1 ∨
      (target (v i) ≠ some x ∧ earliest d v s x ≤ earliest d v (insert i s) x ∧
        earliest d v (insert i s) x ≤ (d.past i).card) := by
    obtain ⟨b, hb, cover, size⟩ := witness d v (insert i s) x
    rcases (prefix_insert hc hi ready).mp hb with rfl | ⟨pre, le⟩
    · exact .inl (size.symm.trans full)
    have miss : target (v i) ≠ some x := fun hit ↦ hi (pre.sub
      (cover (Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., hit⟩)))
    have bound := minimal pre ((removals_mono (Finset.subset_insert i s)).trans cover)
    exact .inr ⟨miss, bound.trans_eq size, size.symm.trans_le le⟩
  split
  · rename_i lost
    exact cases.resolve_right fun ⟨miss, le, cap⟩ ↦
      (le.trans cap).not_gt (lost.resolve_left miss)
  · rename_i pass
    obtain ⟨miss, le⟩ := not_or.mp pass
    obtain ⟨b, pre, cover, size⟩ := witness d v s x
    have live := (prefix_insert hc hi ready).mpr
      (.inr ⟨pre, size.trans_le (le_of_not_gt le)⟩)
    have holds : removals v (insert i s) x ⊆ b := by
      intro j hj
      obtain ⟨mem, gone⟩ := Finset.mem_filter.mp hj
      rcases Finset.mem_insert.mp mem with rfl | mem
      · exact (miss gone).elim
      · exact cover (Finset.mem_filter.mpr ⟨mem, gone⟩)
    refine le_antisymm ((minimal live holds).trans_eq size) ?_
    rcases cases with eq | ⟨_, low, _⟩
    · rw [eq]
      exact (earliest_le d v s x).trans (Nat.le_succ _)
    · exact low

theorem past_gate (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s) :
    ¬ Drops v (s \ d.prior (insert i s)) x ↔ earliest d v s x ≤ (d.past i).card := by
  rw [← covers_iff]
  constructor
  · intro cover
    obtain ⟨pre, le⟩ := old_prior hc hi ready
    exact (minimal pre cover).trans le
  · intro le
    obtain ⟨b, pre, cover, size⟩ := witness d v s x
    have valid := (prefix_insert hc hi ready).mpr (.inr ⟨pre, size.trans_le le⟩)
    have ne : b ≠ insert i s := fun eq ↦ hi (pre.sub (eq.symm ▸ Finset.mem_insert_self ..))
    exact cover.trans (valid.le_prior ne)

theorem member_next (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s) :
    Member d v (insert i s) x ↔
      (Member d v s x ∨ v i = .join x) ∧
      earliest d v s x ≤ (d.past i).card ∧ target (v i) ≠ some x := by
  rw [member_insert hc hi ready, past_gate hc hi ready, ne_eq, target_eq]

theorem pivot_iff {xs : List Nat} (order : Topo d s xs) (hc : d.Closed s)
    (hi : i ∉ s) (ready : d.past i ⊆ s) :
    lastDrop v xs x ≤ pivot (lengths d s) (d.past i).card ↔
      earliest d v s x ≤ (d.past i).card := by
  rw [pivot_eq hc hi ready, lastDrop_le, order.drop_eq hc (old_prior hc hi ready).1,
    past_gate hc hi ready]

def tau (d : DAG) (v : Nat → Event U) (s : View) (x : U) : Nat :=
  earliest (structuralDAG d v) v (structuralView v s) x

abbrev size (v : Nat → Event U) (s : View) : Nat := (structuralView v s).card

theorem tau_le (d : DAG) (v : Nat → Event U) (s : View) (x : U) :
    tau d v s x ≤ size v s := earliest_le _ _ _ _

theorem tau_mem (d : DAG) (v : Nat → Event U) (s : View) (x : U) :
    tau d v s x ∈ stack d v s := earliest_mem _ _ _ _

theorem structural_removals (v : Nat → Event U) (s : View) (x : U) :
    removals v (structuralView v s) x = removals v s x := by
  refine Finset.Subset.antisymm (removals_mono (Finset.filter_subset _ _)) ?_
  intro j hj
  obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hj
  obtain ⟨y, hit⟩ := target_eq.mp eq
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem, by rw [hit]; rfl⟩, eq⟩

theorem tau_zero : tau d v s x = 0 ↔ removals v s x = ∅ := by
  rw [← structural_removals v s x]
  unfold tau
  constructor
  · intro eq
    obtain ⟨b, _, cover, number⟩ := witness (structuralDAG d v) v (structuralView v s) x
    have empty := Finset.card_eq_zero.mp (number.trans eq)
    exact Finset.subset_empty.mp (empty ▸ cover)
  · intro empty
    exact Nat.eq_zero_of_le_zero
      (minimal (Prefix.empty _ _) (by rw [empty]))

theorem active_suffix {xs : List Nat} (order : Topo d s xs) (hc : d.Closed s) :
    Active d v s x ↔
    ∃ j ∈ (structuralOrder v xs).drop (tau d v s x), v j = .join x := by
  obtain ⟨b, pre, _, number⟩ := witness (structuralDAG d v) v (structuralView v s) x
  rw [Active, member_after pre number, ← (order.structural v).drop_eq
    (structural_closed hc v) pre, number]
  simp only [Adds, List.mem_toFinset, tau, structuralOrder]

theorem tau_test (sub : p ⊆ s) (closed : d.Closed p) :
    tau d v s x ≤ size v p ↔
      (removals v s x).card = (removals v p x).card ∧ tau d v p x ∈ stack d v s := by
  have inc : structuralView v p ⊆ structuralView v s := Finset.filter_subset_filter _ sub
  unfold tau size stack
  rw [test_iff inc (structural_closed closed v), structural_removals, structural_removals]

theorem tau_local (sub : p ⊆ s) (closed : d.Closed p) (le : tau d v s x ≤ size v p) :
    tau d v s x = tau d v p x := by
  have inc : structuralView v p ⊆ structuralView v s := Finset.filter_subset_filter _ sub
  exact (local_eq inc (structural_closed closed v) le).1

theorem tau_insert (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s) :
    tau d v (insert i s) x =
      if (v i).structural then
        if target (v i) = some x ∨ size v (d.past i) < tau d v s x
        then size v s + 1 else tau d v s x
      else tau d v s x := by
  unfold tau
  rw [structural_insert]
  split
  · exact earliest_insert (structural_closed hc v) (structural_out v hi)
      (structural_ready v ready)
  · rfl

theorem active_next (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s) :
    Active d v (insert i s) x ↔
      if (v i).structural then
        (Active d v s x ∨ v i = .join x) ∧
          tau d v s x ≤ size v (d.past i) ∧ target (v i) ≠ some x
      else Active d v s x := by
  unfold Active
  rw [structural_insert]
  split
  · exact member_next (structural_closed hc v) (structural_out v hi)
      (structural_ready v ready)
  · rfl

theorem stable_tau (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s)
    (now : Active d v (insert i s) x) : tau d v (insert i s) x = tau d v s x := by
  rw [tau_insert hc hi ready]
  rw [active_next hc hi ready] at now
  split
  · rename_i real
    rw [ite_eq_left real] at now
    exact ite_eq_right (not_or.mpr ⟨now.2.2, now.2.1.not_gt⟩)
  · rfl

theorem join_iff (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s)
    (act : v i = .join x) :
    Active d v (insert i s) x ↔
      (removals v s x).card = (removals v (d.past i) x).card ∧
        tau d v (d.past i) x ∈ stack d v s := by
  rw [active_next hc hi ready, ← tau_test ready (d.past_closed i)]
  simp [act, Event.structural, target]

theorem joined_tau (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s)
    (act : v i = .join x) (now : Active d v (insert i s) x) :
    tau d v (insert i s) x = tau d v (d.past i) x := by
  rw [stable_tau hc hi ready now]
  exact tau_local ready (d.past_closed i)
    ((tau_test ready (d.past_closed i)).mpr ((join_iff hc hi ready act).mp now))

theorem update_iff (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s)
    (rot : v i = .update y) :
    Active d v (insert i s) x ↔ Active d v s x ∧ tau d v s x ≤ size v (d.past i) := by
  rw [active_next hc hi ready]
  simp [rot, Event.structural, target]

theorem remove_iff (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s)
    {a : U} (rm : v i = .remove a y) :
    Active d v (insert i s) x ↔
      Active d v s x ∧ tau d v s x ≤ size v (d.past i) ∧ x ≠ y := by
  rw [active_next hc hi ready]
  simp [rm, Event.structural, target, ne_comm]

theorem grant_iff {a : U} (grant : v i = .grant a y) :
    (Active d v (insert i s) x ↔ Active d v s x) ∧
    tau d v (insert i s) x = tau d v s x ∧ stack d v (insert i s) = stack d v s := by
  simp [Active, tau, stack, structural_insert, grant, Event.structural]

theorem sequential (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s)
    (full : size v (d.past i) = size v s) :
    (Active d v (insert i s) x ↔
      (Active d v s x ∨ v i = .join x) ∧ target (v i) ≠ some x) ∧
    tau d v (insert i s) x =
      if target (v i) = some x then size v s + 1 else tau d v s x := by
  have le := tau_le d v s x
  rw [active_next hc hi ready, tau_insert hc hi ready, full]
  by_cases real : (v i).structural = true
  · simp [real, le, le.not_gt]
  · cases eq : v i <;> simp [eq, Event.structural, target] at real ⊢

section OrderedTable

variable {xs : List U} {key : U → Nat} {cap : Nat}

def scan (key : U → Nat) (cap : Nat) : List U → List U × Nat
  | [] => ([], 0)
  | a :: rest =>
    if key a ≤ cap then
      let out := scan key cap rest
      (a :: out.1, out.2 + 1)
    else ([], 1)

omit [DecidableEq U] in
theorem scan_reads (key : U → Nat) (cap : Nat) (xs : List U) :
    (scan key cap xs).2 ≤ (scan key cap xs).1.length + 1 := by
  induction xs with
  | nil => simp [scan]
  | cons a rest ih =>
    rw [scan]
    split
    · simp only [List.length_cons]
      omega
    · exact le_rfl

omit [DecidableEq U] in
theorem scan_exact (sorted : xs.Pairwise (fun a b ↦ key a ≤ key b)) (cap : Nat) :
    (scan key cap xs).1 = xs.filter (fun x ↦ decide (key x ≤ cap)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨small, tail⟩ := List.pairwise_cons.mp sorted
    rw [scan, List.filter_cons]
    simp only [decide_eq_true_eq]
    split
    · simp only [ih tail]
    · rename_i stop
      exact (List.filter_eq_nil_iff.mpr fun x hx le ↦
        stop ((small x hx).trans (of_decide_eq_true le))).symm

structure Table (d : DAG) (v : Nat → Event U) (s : View) (key : U → Nat) (xs : List U) :
    Prop where
  listed : ∀ x, x ∈ xs ↔ Active d v s x
  nodup : xs.Nodup
  sorted : xs.Pairwise (fun a b ↦ key a ≤ key b)
  correct : ∀ x ∈ xs, key x = tau d v s x

theorem Table.scan_iff (old : Table d v s key xs) :
    x ∈ (scan key cap xs).1 ↔ Active d v s x ∧ tau d v s x ≤ cap := by
  rw [scan_exact old.sorted, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨mem, le⟩
    exact ⟨(old.listed x).mp mem, (old.correct x mem) ▸ le⟩
  · rintro ⟨act, le⟩
    have mem := (old.listed x).mpr act
    exact ⟨mem, (old.correct x mem).symm ▸ le⟩

theorem Table.next (old : Table d v s key xs)
    (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s) (real : (v i).structural) :
    Active d v (insert i s) x ↔
      (x ∈ (scan key (size v (d.past i)) xs).1 ∧ target (v i) ≠ some x) ∨
      (v i = .join x ∧ (removals v s x).card = (removals v (d.past i) x).card ∧
        tau d v (d.past i) x ∈ stack d v s) := by
  rw [active_next hc hi ready, ite_eq_left real, old.scan_iff,
    ← tau_test ready (d.past_closed _)]
  by_cases hit : v i = .join x
  · simp [hit, target]
  · simp [hit, and_assoc]

theorem Table.key_preserved (old : Table d v s key xs)
    (hc : d.Closed s) (hi : i ∉ s) (ready : d.past i ⊆ s)
    (member : x ∈ xs) (now : Active d v (insert i s) x) :
    key x = tau d v (insert i s) x :=
  (old.correct x member).trans (stable_tau hc hi ready now).symm

theorem Table.cost {g : History U} (old : Table g.dag g.event s key xs)
    (hc : g.dag.Closed s) (hi : i ∉ s) (ready : g.dag.past i ⊆ s)
    (real : (g.event i).structural) :
    let out := scan key (size g.event (g.dag.past i)) xs
    let n := (Roster.members g (insert i s)).card
    out.1.length ≤ n + 1 ∧ out.2 ≤ n + 2 := by
  intro out n
  have nd : out.1.Nodup := by
    dsimp only [out]
    rw [scan_exact old.sorted]
    exact old.nodup.filter _
  have stays (x : U) (mem : x ∈ out.1.toFinset) (ne : target (g.event i) ≠ some x) :
      x ∈ Roster.members g (insert i s) :=
    Roster.mem_members.mpr ((old.next hc hi ready real).mpr
      (.inl ⟨List.mem_toFinset.mp mem, ne⟩))
  have bound : out.1.length ≤ n + 1 := by
    rw [← List.toFinset_card_of_nodup nd]
    cases eq : target (g.event i) with
    | none =>
      have sub : out.1.toFinset ⊆ Roster.members g (insert i s) :=
        fun x hx ↦ stays x hx (by rw [eq]; simp)
      exact (Finset.card_le_card sub).trans (Nat.le_succ _)
    | some y =>
      have sub : out.1.toFinset ⊆ insert y (Roster.members g (insert i s)) := by
        intro x hx
        by_cases hit : x = y
        · exact Finset.mem_insert.mpr (.inl hit)
        exact Finset.mem_insert_of_mem (stays x hx (by rw [eq]; simp [Ne.symm hit]))
      exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  exact ⟨bound, (scan_reads _ _ _).trans (Nat.add_le_add_right bound 1)⟩

end OrderedTable

section Sender

variable {g h : History U} {creator : U} {a : Event U}

omit [DecidableEq U] in
theorem prefix_stable (ext : g.Extends h) (sub : s ⊆ g.seen) :
    Prefix (structuralDAG h.dag h.event) (structuralView h.event s) b ↔
      Prefix (structuralDAG g.dag g.event) (structuralView g.event s) b := by
  rw [ext.structure_eq sub]
  have same (j : Nat) (hj : j ∈ structuralView g.event s) :
      (structuralDAG h.dag h.event).past j = (structuralDAG g.dag g.event).past j := by
    have mem := sub (Finset.mem_filter.mp hj).1
    change structuralView h.event (h.dag.past j) = structuralView g.event (g.dag.past j)
    rw [ext.past j mem, ext.structure_eq (g.closed j mem)]
  constructor
  · intro pre
    exact ⟨pre.sub, fun i hi j hj out ↦ (same j hj) ▸ pre.before i hi j hj out⟩
  · intro pre
    exact ⟨pre.sub, fun i hi j hj out ↦ (same j hj).symm ▸ pre.before i hi j hj out⟩

omit [DecidableEq U] in
theorem stack_stable (ext : g.Extends h) (sub : s ⊆ g.seen) :
    stack h.dag h.event s = stack g.dag g.event s := by
  ext k
  simp only [stack, mem_lengths, prefix_stable ext sub]

theorem removals_stable (ext : g.Extends h) (sub : s ⊆ g.seen) :
    removals h.event s x = removals g.event s x :=
  Finset.filter_congr fun i hi ↦ by rw [ext.event i (sub hi)]

theorem tau_stable (ext : g.Extends h) (sub : s ⊆ g.seen) :
    tau h.dag h.event s x = tau g.dag g.event s x := by
  have same : removals h.event (structuralView h.event s) x =
      removals g.event (structuralView g.event s) x := by
    rw [structural_removals, structural_removals, removals_stable ext sub]
  apply le_antisymm
  · obtain ⟨b, pre, cover, number⟩ :=
      witness (structuralDAG g.dag g.event) g.event (structuralView g.event s) x
    exact (minimal ((prefix_stable ext sub).mpr pre) (same.symm ▸ cover)).trans_eq number
  · obtain ⟨b, pre, cover, number⟩ :=
      witness (structuralDAG h.dag h.event) h.event (structuralView h.event s) x
    exact (minimal ((prefix_stable ext sub).mp pre) (same ▸ cover)).trans_eq number

theorem update_arrival (allow : Roster.Permit g creator (.update x) a)
    (sub : s ⊆ g.seen) (hc : g.dag.Closed s) (ready : g.inbox x ⊆ s) :
    let h := g.publish a
    let next := insert g.rank s
    let past := g.inbox x
    latest h.event next x = some g.rank ∧
    (activations h.event next x).card =
      (if Policy.joined x a then (activations g.event s x).card + 1
      else (activations g.event s x).card) ∧
    (Active h.dag h.event next x ↔
      if Policy.joined x a then
        (removals g.event s x).card = (removals g.event past x).card ∧
          tau g.dag g.event past x ∈ stack g.dag g.event s
      else Active g.dag g.event s x ∧ tau g.dag g.event s x ≤ size g.event past) ∧
    (Active h.dag h.event next x → tau h.dag h.event next x = tau g.dag g.event past x) := by
  dsimp only
  have row := Policy.update_row allow
  have author := Event.author_of_row row
  have real : a.structural = true := by cases a <;> cases row <;> rfl
  have notGone : target a ≠ some x := by cases a <;> cases row <;> simp [target]
  have ext := g.publish_extends a
  have closed := ext.closed sub hc
  have fresh : g.rank ∉ s := fun hit ↦ g.fresh (sub hit)
  have known : g.rank ∈ (g.publish a).seen := Finset.mem_insert_self ..
  have past : (g.publish a).dag.past g.rank = g.inbox x := by
    rw [History.publish_past, author]
  have ready' : (g.publish a).dag.past g.rank ⊆ s := past.symm ▸ ready
  have basis : Active (g.publish a).dag (g.publish a).event (insert g.rank s) x ↔
      (Active g.dag g.event s x ∨ a = .join x) ∧
        tau g.dag g.event s x ≤ size g.event (g.inbox x) := by
    rw [active_next closed fresh ready', History.publish_event, ite_eq_left real,
      ext.active sub, tau_stable ext sub, past, size, ext.structure_eq (g.sub x)]
    exact and_congr_right fun _ ↦ and_iff_left notGone
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Roster.latest_insert (sub.trans ext.seen) closed known fresh, History.publish_event,
      ite_eq_left row]
  · have old : activations (g.publish a).event s x = activations g.event s x :=
      Finset.filter_congr fun j hj ↦ by rw [ext.event j (sub hj)]
    rw [activation_count fresh, History.publish_event, old]
  · rw [basis, ← tau_test ready (g.localClosed x)]
    split
    · rename_i hit
      simp [Policy.joined_iff.mp hit]
    · rename_i miss
      simp [mt Policy.joined_iff.mpr miss]
  · intro now
    rw [stable_tau closed fresh ready' now, tau_stable ext sub]
    exact tau_local ready (g.localClosed x) (basis.mp now).2

end Sender

section Suffix

variable {zs : List Nat}

theorem lengths_suffix (top : Topo d s zs) (hc : d.Closed s) :
    k ∈ lengths d s ↔ k ≤ s.card ∧ ∀ j ∈ zs.drop k, k ≤ (d.past j).card := by
  rw [mem_lengths]
  constructor
  · rintro ⟨b, pre, rfl⟩
    refine ⟨Finset.card_le_card pre.sub, ?_⟩
    intro j hj
    have mem := List.mem_toFinset.mpr hj
    rw [top.drop_eq hc pre] at mem
    obtain ⟨inside, out⟩ := Finset.mem_sdiff.mp mem
    exact Finset.card_le_card fun i hi ↦ pre.before i hi j inside out
  · rintro ⟨cap, later⟩
    let b := (zs.take k).toFinset
    have sub : b ⊆ s := by
      intro z hz
      rw [← top.listed, List.mem_toFinset]
      exact List.mem_of_mem_take (List.mem_toFinset.mp hz)
    have len : b.card = k := by
      have enough : k ≤ zs.length := by
        rw [← top.listed, List.toFinset_card_of_nodup top.nodup] at cap
        exact cap
      exact (List.toFinset_card_of_nodup top.nodup.take).trans
        (List.length_take.trans (min_eq_left enough))
    have dominates (j : Nat) (inside : j ∈ s) (out : j ∉ b) : b ⊆ d.past j := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        by_cases small : d.past j ⊆ b
        · have all := inside
          rw [← top.listed, List.mem_toFinset, ← List.take_append_drop k zs,
            List.mem_append] at all
          have mem := all.resolve_left fun early ↦ out (List.mem_toFinset.mpr early)
          have eq := Finset.eq_of_subset_of_card_le small (len.trans_le (later j mem))
          exact eq.symm.subset
        obtain ⟨z, past, after⟩ := Finset.not_subset.mp small
        exact (ih z (d.ranked past) (hc j inside past) after).trans (d.trans past)
    exact ⟨b, ⟨sub, fun _ hi z hz out ↦ dominates z hz out hi⟩, len⟩

omit [DecidableEq U] in
theorem stack_suffix (top : Topo d s zs) (hc : d.Closed s) :
    k ∈ stack d v s ↔ k ≤ size v s ∧
      ∀ j ∈ (structuralOrder v zs).drop k, k ≤ size v (d.past j) :=
  lengths_suffix (top.structural v) (structural_closed hc v)

end Suffix

end Proofs.BeeKEM.Variants.C1.Threshold

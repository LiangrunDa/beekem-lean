module

public import Proofs.BeeKEM.Security.GeneralSelectNeeds

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

variable {m q k n : Nat} {M : Mask m q} {g : DAG} {qs : List (Query (User m))}
  {b : User m} {i j : Slot q}

abbrev Depends (g : DAG) (qs : List (Query (User m))) (i j : Slot q) : Prop :=
  Relation.ReflTransGen (RequiresRow g qs) i j

def NeedsInitial (g : DAG) (qs : List (Query (User m))) (i : Slot q) (b : User m) : Prop :=
  ∃ j, Depends g qs i j ∧ RequiresInitial g qs j b

theorem Depends.le (path : Depends g qs i j) : j ≤ i := by
  induction path with
  | refl => exact le_rfl
  | tail _ step ih => exact step.lt.le.trans ih

theorem Depends.in_view (path : Depends g qs i j) : j.val+1 ∈ g.atEvent (i.val+1) := by
  induction path with
  | refl => exact Finset.mem_insert_self ..
  | tail _ step ih =>
    exact Finset.mem_insert_of_mem (before_of_before_at step.before ih)

theorem Mask.Required.row (required : M.Required g qs) (active : M.row i = true)
    (path : Depends g qs i j) : M.row j = true := by
  induction path with
  | refl => exact active
  | tail _ step ih => exact (required _ ih).2 _ step

theorem Mask.Required.initial (required : M.Required g qs) (active : M.row i = true)
    (need : NeedsInitial g qs i b) : M.initial b = true := by
  obtain ⟨j, path, leaf⟩ := need
  exact (required _ (required.row active path)).1 _ leaf

namespace Scan

def reached (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Nat → Finset (Slot q)
  | 0 => {i}
  | n+1 =>
    let prev := reached g qs i n
    prev ∪ Finset.univ.filter fun j ↦ ∃ a ∈ prev, needsRow g qs a j = true

theorem step_iff : j ∈ reached g qs i (n+1) ↔
    j ∈ reached g qs i n ∨ ∃ a ∈ reached g qs i n, RequiresRow g qs a j := by
  simp only [reached, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    needsRow_iff]

theorem reached_sound (mem : j ∈ reached g qs i n) : Depends g qs i j := by
  induction n generalizing j with
  | zero =>
    obtain rfl := Finset.mem_singleton.mp mem
    exact .refl
  | succ _ ih =>
    rcases step_iff.mp mem with old | ⟨a, earlier, edge⟩
    · exact ih old
    · exact (ih earlier).tail edge

theorem reached_self (g : DAG) (qs : List (Query (User m))) (i : Slot q) (n : Nat) :
    i ∈ reached g qs i n := by
  induction n with
  | zero => exact Finset.mem_singleton_self _
  | succ _ ih => exact step_iff.mpr (.inl ih)

theorem reached_complete (path : Depends g qs i j) (fuel : i.val ≤ j.val+n) :
    j ∈ reached g qs i n := by
  induction n generalizing j with
  | zero =>
    have eq : i = j := le_antisymm (show i ≤ j from fuel) (Depends.le path)
    subst j
    exact reached_self ..
  | succ n ih =>
    rcases path.cases_tail with eq | ⟨a, earlier, step⟩
    · subst j
      exact reached_self ..
    · have lt : j.val < a.val := step.lt
      exact step_iff.mpr (.inr ⟨a, ih earlier (by omega), step⟩)

theorem reached_iff : j ∈ reached g qs i q ↔ Depends g qs i j :=
  ⟨reached_sound, fun path ↦ reached_complete path (by have := i.isLt; omega)⟩

end Scan

def least (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Mask m q :=
  let rows := Scan.reached g qs i q
  { initial := fun b ↦ decide (∃ j ∈ rows, Scan.needsLeaf g qs j b = true)
    row := fun j ↦ decide (j ∈ rows) }

theorem least_row : (least g qs i).row j = true ↔ Depends g qs i j := by
  simp only [least, decide_eq_true_eq, Scan.reached_iff]

theorem least_initial : (least g qs i).initial b = true ↔ NeedsInitial g qs i b := by
  simp only [least, decide_eq_true_eq, Scan.reached_iff, Scan.needsLeaf_iff, NeedsInitial]

theorem least_active (g : DAG) (qs : List (Query (User m))) (i : Slot q) :
    (least g qs i).row i = true := least_row.mpr .refl

theorem least_required (g : DAG) (qs : List (Query (User m))) (i : Slot q) :
    (least g qs i).Required g qs := by
  intro j mark
  have path := least_row.mp mark
  exact ⟨fun b need ↦ least_initial.mpr ⟨j, path, need⟩,
    fun _ edge ↦ least_row.mpr (path.tail edge)⟩

theorem least_subset (required : M.Required g qs) (active : M.row i = true) :
    (∀ b, (least g qs i).initial b = true → M.initial b = true) ∧
    (∀ j, (least g qs i).row j = true → M.row j = true) :=
  ⟨fun _ h ↦ required.initial active (least_initial.mp h),
    fun _ h ↦ required.row active (least_row.mp h)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select

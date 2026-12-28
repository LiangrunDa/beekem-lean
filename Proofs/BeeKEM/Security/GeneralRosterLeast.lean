module

public import Proofs.BeeKEM.Security.GeneralRosterRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

variable {m q k n c : Nat} {M : Mask m q} {g : DAG} {qs : List (Query (User m))}
  {b : User m} {i j : Slot q}

structure Descent (q : Nat) where
  edge : Slot q → Slot q → Prop
  test : Slot q → Slot q → Bool
  spec : ∀ i j, test i j = true ↔ edge i j
  lt : ∀ i j, edge i j → j < i

namespace Descent

variable (d : Descent q)

def reached (i : Slot q) : Nat → Finset (Slot q)
  | 0 => {i}
  | n+1 =>
    let prev := reached i n
    prev ∪ Finset.univ.filter fun j ↦ ∃ a ∈ prev, d.test a j = true

theorem step_iff : j ∈ d.reached i (n+1) ↔
    j ∈ d.reached i n ∨ ∃ a ∈ d.reached i n, d.edge a j := by
  simp only [reached, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, d.spec]

theorem sound (mem : j ∈ d.reached i n) : Relation.ReflTransGen d.edge i j := by
  induction n generalizing j with
  | zero =>
    obtain rfl := Finset.mem_singleton.mp mem
    exact .refl
  | succ _ ih =>
    rcases d.step_iff.mp mem with old | ⟨a, earlier, edge⟩
    · exact ih old
    · exact (ih earlier).tail edge

theorem reached_self (i : Slot q) (n : Nat) : i ∈ d.reached i n := by
  induction n with
  | zero => exact Finset.mem_singleton_self _
  | succ _ ih => exact d.step_iff.mpr (.inl ih)

theorem le (path : Relation.ReflTransGen d.edge i j) : j ≤ i := by
  induction path with
  | refl => exact le_rfl
  | tail _ step ih => exact (d.lt _ _ step).le.trans ih

theorem complete (path : Relation.ReflTransGen d.edge i j) (fuel : i.val ≤ j.val+n) :
    j ∈ d.reached i n := by
  induction n generalizing j with
  | zero =>
    have eq : i = j := le_antisymm (show i ≤ j from fuel) (d.le path)
    subst j
    exact d.reached_self ..
  | succ n ih =>
    rcases path.cases_tail with eq | ⟨a, earlier, step⟩
    · subst j
      exact d.reached_self ..
    · have lt : j.val < a.val := d.lt a j step
      exact d.step_iff.mpr (.inr ⟨a, ih earlier (by omega), step⟩)

theorem reached_iff : j ∈ d.reached i i.val ↔ Relation.ReflTransGen d.edge i j :=
  ⟨d.sound, fun path ↦ d.complete path (Nat.le_add_left ..)⟩

end Descent

abbrev RosterDepends (g : DAG) (qs : List (Query (User m))) (i j : Slot q) : Prop :=
  Relation.ReflTransGen (RosterRow g qs) i j

def RosterNeeds (g : DAG) (qs : List (Query (User m))) (i : Slot q) (b : User m) : Prop :=
  ∃ j, RosterDepends g qs i j ∧ RosterInitial g qs j b

theorem RosterDepends.depends (path : RosterDepends g qs i j) : Depends g qs i j := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail step.required

theorem RosterDepends.in_view (path : RosterDepends g qs i j) :
    j.val+1 ∈ g.atEvent (i.val+1) := path.depends.in_view

theorem RosterNeeds.needs (need : RosterNeeds g qs i b) : NeedsInitial g qs i b := by
  obtain ⟨j, path, leaf⟩ := need
  exact ⟨j, path.depends, leaf.1⟩

theorem Mask.Rostered.row (required : M.Rostered g qs) (active : M.row i = true)
    (path : RosterDepends g qs i j) : M.row j = true := by
  induction path with
  | refl => exact active
  | tail _ step ih => exact (required _ ih).2 _ step

theorem Mask.Rostered.initial (required : M.Rostered g qs) (active : M.row i = true)
    (need : RosterNeeds g qs i b) : M.initial b = true := by
  obtain ⟨j, path, leaf⟩ := need
  exact (required _ (required.row active path)).1 _ leaf

def rosterDescent (g : DAG) (qs : List (Query (User m))) : Descent q :=
  ⟨RosterRow g qs, Scan.rosterRow g qs, fun _ _ ↦ Scan.rosterRow_iff, fun _ _ h ↦ h.lt⟩

theorem roster_reached :
    j ∈ (rosterDescent g qs).reached i i.val ↔ RosterDepends g qs i j :=
  (rosterDescent g qs).reached_iff

def rosterLeast (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Mask m q :=
  let rows := (rosterDescent g qs).reached i i.val
  { initial := fun b ↦ decide (∃ j ∈ rows, Scan.rosterLeaf g qs j b = true)
    row := fun j ↦ decide (j ∈ rows) }

theorem rosterLeast_row : (rosterLeast g qs i).row j = true ↔ RosterDepends g qs i j := by
  simp only [rosterLeast, decide_eq_true_eq, roster_reached]

theorem rosterLeast_initial : (rosterLeast g qs i).initial b = true ↔ RosterNeeds g qs i b := by
  simp only [rosterLeast, decide_eq_true_eq, roster_reached, Scan.rosterLeaf_iff, RosterNeeds]

theorem rosterLeast_active (g : DAG) (qs : List (Query (User m))) (i : Slot q) :
    (rosterLeast g qs i).row i = true := rosterLeast_row.mpr .refl

theorem rosterLeast_rostered (g : DAG) (qs : List (Query (User m))) (i : Slot q) :
    (rosterLeast g qs i).Rostered g qs := by
  intro j mark
  have path := rosterLeast_row.mp mark
  exact ⟨fun b need ↦ rosterLeast_initial.mpr ⟨j, path, need⟩,
    fun _ edge ↦ rosterLeast_row.mpr (path.tail edge)⟩

theorem rosterLeast_subset (required : M.Rostered g qs) (active : M.row i = true) :
    (∀ b, (rosterLeast g qs i).initial b = true → M.initial b = true) ∧
    (∀ j, (rosterLeast g qs i).row j = true → M.row j = true) :=
  ⟨fun _ h ↦ required.initial active (rosterLeast_initial.mp h),
    fun _ h ↦ required.row active (rosterLeast_row.mp h)⟩

theorem rosterLeast_sub_least (g : DAG) (qs : List (Query (User m))) (i : Slot q) :
    (∀ b, (rosterLeast g qs i).initial b = true → (least g qs i).initial b = true) ∧
    (∀ j, (rosterLeast g qs i).row j = true → (least g qs i).row j = true) :=
  rosterLeast_subset (least_required _ _ _).rostered (least_active ..)

theorem rosterLeast_timed (required : M.Rostered g qs) (active : M.row i = true)
    (timed : M.Timed g qs k c) : (rosterLeast g qs i).Timed g qs k c := by
  obtain ⟨initial, row⟩ := rosterLeast_subset required active
  exact ⟨fun b hb ↦ timed.1 b (initial b hb), fun j hj ↦ timed.2 j (row j hj)⟩

theorem rosterLeast_timed_iff : (rosterLeast g qs i).Timed g qs k c ↔
    ∃ M : Mask m q, M.row i = true ∧ M.Rostered g qs ∧ M.Timed g qs k c :=
  ⟨fun ok ↦ ⟨_, rosterLeast_active .., rosterLeast_rostered _ _ _, ok⟩,
    fun ⟨_, active, required, timed⟩ ↦ rosterLeast_timed required active timed⟩

end Proofs.BeeKEM.Security.Live.Wide.Select

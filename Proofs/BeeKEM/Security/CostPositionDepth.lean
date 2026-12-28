module

public import Proofs.BeeKEM.Security.CostPositionRoster
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost

variable {U : Type} {P : Suite} {g : DAG} {s : View} {q : Nat}

def candidates (g : DAG) (xs : List Nat) : Tick (List Nat) :=
  collect (fun k ↦
    (every xs (fun i ↦ every xs (fun j ↦
      ⟨decide (i < k → k ≤ j → i ∈ g.past j), 5⟩))).map
        (fun yes ↦ if yes then some k else none)) xs

theorem mem_candidates (g : DAG) (s : View) (k : Nat) :
    k ∈ (candidates g s.sort).value ↔ k ∈ g.cuts s := by
  rw [candidates, collect_mem]
  simp only [Tick.map, Finset.mem_sort, every_true, decide_eq_true_eq, DAG.cuts, Finset.mem_filter]
  constructor
  · rintro ⟨i, hi, hit⟩
    split at hit
    · cases hit
      exact ⟨hi, by assumption⟩
    · contradiction
  · rintro ⟨hk, ok⟩
    exact ⟨k, hk, ite_eq_left ok⟩

def maximum : List Nat → Nat
  | [] => 0
  | i :: rest => max i (maximum rest)

theorem maximum_le {xs : List Nat} {k : Nat} (h : ∀ i ∈ xs, i ≤ k) : maximum xs ≤ k := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i rest ih =>
    exact max_le (h _ List.mem_cons_self) (ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)))

theorem le_maximum {xs : List Nat} {k : Nat} (h : k ∈ xs) : k ≤ maximum xs := by
  induction xs with
  | nil => contradiction
  | cons i rest ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem maximum_candidates (g : DAG) (s : View) :
    maximum (candidates g s.sort).value = g.cut s := by
  by_cases hs : s.Nonempty
  · refine le_antisymm (maximum_le fun i hi ↦ ?_)
      (le_maximum ((mem_candidates _ _ _).mpr (g.cut_mem hs)))
    rw [DAG.cut, dite_eq_left hs]
    exact Finset.le_max' _ _ ((mem_candidates _ _ _).mp hi)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [candidates, collect, maximum, DAG.cut]

def divide (g : DAG) (s : View) : Tick (View × List Nat) :=
  let xs := s.sort
  let marks := candidates g xs
  let k := maximum marks.value
  ⟨(s.filter (· < k), (s.filter (k ≤ ·)).sort),
    marks.steps + 2 * marks.value.length + 6 * xs.length + 5⟩

theorem divide_value (g : DAG) (s : View) :
    (divide g s).value = (g.prior s, (g.batch s).sort) := by
  simp only [divide, maximum_candidates, DAG.prior, DAG.batch]

def divideBound (q : Nat) :=
  scanBound q (scanBound q (scanBound q 5) + 1) + 2 * q + 6 * q + 5

theorem divide_steps (g : DAG) (size : s.card ≤ q) : (divide g s).steps ≤ divideBound q := by
  have len : s.sort.length ≤ q := by simpa using size
  have count : (candidates g s.sort).value.length ≤ q := (collect_length _ _).trans len
  have scan : (candidates g s.sort).steps ≤ scanBound q (scanBound q (scanBound q 5) + 1) := by
    apply collect_steps len
    intro _ _
    exact Nat.succ_le_succ
      (every_steps len (fun _ _ ↦ every_steps len (fun _ _ ↦ le_refl 5)))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add scan
    (Nat.mul_le_mul_left 2 count)) (Nat.mul_le_mul_left 6 len)) 5

theorem divide_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ divideBound (q z)) :=
  let inner := scan_poly hq (scan_poly hq (PolyBound.const 5))
  let all := scan_poly hq (inner.add (PolyBound.const 1))
  ((all.add ((PolyBound.const 2).mul hq)).add ((PolyBound.const 6).mul hq)).add
    (PolyBound.const 5)

theorem size_split (g : DAG) (s : View) :
    s.card = (g.prior s).card + (g.batch s).card := by
  conv => lhs; rw [← g.partition s]
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun i a b ↦ g.not_past _ (g.before_batch a b)

variable [DecidableEq U] {w : Sample U P}

def reconstruct (w : Sample U P) (s : View) : Tick (Roster U) :=
  if hs : s.Nonempty then
    let parts := divide w.net.dag s
    let older := reconstruct w parts.value.1
    let last := Roster.applyEdits w.ops older.value parts.value.2
    ⟨last.value, parts.steps + older.steps + last.steps + 1⟩
  else ⟨Roster.initial w.net.creator, 1⟩
termination_by s.card
decreasing_by
  simp only [divide_value]
  exact Finset.card_lt_card (w.net.dag.prior_lt hs)

theorem edit_list (sub : s ⊆ w.seen) :
    (w.net.dag.batch s).sort.map (fun i ↦ Edit.action (w.ops i)) =
      (w.net.payload s).map Edit.message := by
  rw [Network.payload, List.map_map]
  apply List.map_congr_left
  intro i hi
  rw [Finset.mem_sort] at hi
  have seen := sub (w.net.dag.batch_sub s hi)
  simp only [Function.comp_apply, (w.honest i seen).2, Edit.send]

theorem reconstruct_tracks (sub : s ⊆ w.seen) :
    (reconstruct w s).value.Tracks (w.net.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have smaller := w.net.dag.prior_lt hs
      have earlier := ih _ smaller (smaller.1.trans sub)
      rw [reconstruct, dite_eq_left hs, Network.materialize, dite_eq_left hs]
      simp only [divide_value, Roster.applyEdits_value]
      split
      · rename_i h
        let i := s.max' hs
        have one : w.net.dag.batch s = {i} :=
          (congrArg w.net.dag.batch h).trans (w.net.dag.batch_event _)
        have pre : w.net.dag.prior s = w.net.dag.past i :=
          (congrArg w.net.dag.prior h).trans (w.net.dag.prior_event _)
        obtain ⟨enabled, eq⟩ := w.honest i (sub (s.max'_mem hs))
        rw [← pre] at enabled eq
        rw [one, Finset.sort_singleton, List.map_singleton, eq]
        exact earlier.single enabled _
      · rw [edit_list sub]
        exact earlier.merge _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, reconstruct, Network.start]
      simp only [Finset.not_nonempty_empty, dite_false]
      exact Roster.initial_tracks _ _

theorem reconstruct_length (w : Sample U P) (s : View) :
    (reconstruct w s).value.members.length ≤ s.card + 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have earlier := ih _ (w.net.dag.prior_lt hs)
      rw [reconstruct, dite_eq_left hs]
      simp only [divide_value, Roster.applyEdits_value]
      apply (Roster.bulk_length _ _).trans
      rw [List.length_map, Finset.length_sort, size_split w.net.dag s]
      omega
    · rw [reconstruct, dite_eq_right hs]
      exact Nat.succ_le_succ (Nat.zero_le _)

def layerBound (q : Nat) := divideBound q + Roster.editsBound q + 1

theorem reconstruct_steps (w : Sample U P) (size : s.card ≤ q) :
    (reconstruct w s).steps ≤ s.card * layerBound q + 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let g := w.net.dag
      have lt : (g.prior s).card < s.card := Finset.card_lt_card (g.prior_lt hs)
      have earlier := ih _ (g.prior_lt hs) (lt.le.trans size)
      have total := size_split g s
      have slots := reconstruct_length w (g.prior s)
      have num : (g.batch s).sort.length = (g.batch s).card := Finset.length_sort _
      have final := Roster.applyEdits_steps w.ops (r := (reconstruct w (g.prior s)).value)
        (is := (g.batch s).sort) (q := q) (by omega) (by omega)
      have h := Nat.mul_le_mul_right (layerBound q) lt
      rw [Nat.succ_mul] at h
      rw [reconstruct, dite_eq_left hs]
      simp only [divide_value]
      exact (Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (divide_steps g size) earlier) final) 1).trans
          (by unfold layerBound at h ⊢; omega)
    · rw [reconstruct, dite_eq_right hs]
      exact Nat.succ_le_succ (Nat.zero_le _)

def height (w : Sample U P) (s : View) : Tick Nat :=
  let slots := reconstruct w s
  ⟨Nat.clog 2 (slots.value.seats + 1), slots.steps + 2⟩

theorem height_value (sub : s ⊆ w.seen) :
    (height w s).value = (w.net.materialize s).depth := by
  simp only [height, (reconstruct_tracks sub).count, (materialize_fits w.net s).height]

def heightBound (q : Nat) := q * layerBound q + 3

theorem height_steps (w : Sample U P) (size : s.card ≤ q) :
    (height w s).steps ≤ heightBound q :=
  Nat.add_le_add_right ((reconstruct_steps w size).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ size) 1)) 2

theorem height_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ heightBound (q z)) :=
  let layer := ((divide_poly hq).add (Roster.edits_poly hq)).add (PolyBound.const 1)
  (hq.mul layer).add (PolyBound.const 3)

theorem height_input (sub : s ⊆ w.seen) :
    (reconstruct w s).value.seats + 1 ≤ s.card + 2 := by
  rw [(reconstruct_tracks sub).count]
  have cap : addCountOn w.net s ≤ s.card := Finset.card_filter_le _ _
  exact Nat.succ_le_succ ((materialize_fits w.net s).used.trans (Nat.succ_le_succ cap))

end Proofs.BeeKEM.Security.Cost

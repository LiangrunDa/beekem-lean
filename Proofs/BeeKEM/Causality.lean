module

public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace Proofs.BeeKEM

abbrev View := Finset Nat

structure DAG where
  past : Nat → View
  ranked : ∀ {i j}, i ∈ past j → i < j
  trans : ∀ {i j}, i ∈ past j → past i ⊆ past j

namespace DAG

variable (g : DAG) {s : View} {i j : Nat}

def Closed (s : View) : Prop := ∀ i ∈ s, g.past i ⊆ s

def atEvent (i : Nat) : View := insert i (g.past i)

@[simp] theorem not_past (i : Nat) : i ∉ g.past i := fun h ↦ (lt_irrefl i) (g.ranked h)

theorem past_closed (i : Nat) : g.Closed (g.past i) := fun _ h ↦ g.trans h

theorem event_closed (i : Nat) : g.Closed (g.atEvent i) := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | h
  · exact Finset.subset_insert _ _
  · exact (g.trans h).trans (Finset.subset_insert _ _)

theorem past_lt (hc : g.Closed s) (hi : i ∈ s) : g.past i ⊂ s :=
  ⟨hc i hi, fun h ↦ g.not_past i (h hi)⟩

theorem event_subset (hc : g.Closed s) (hi : i ∈ s) : g.atEvent i ⊆ s :=
  Finset.insert_subset hi (hc i hi)

theorem max_event (i : Nat) (h : (g.atEvent i).Nonempty) : (g.atEvent i).max' h = i := by
  apply le_antisymm
  · apply Finset.max'_le
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact le_rfl
    · exact (g.ranked h).le
  · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

def cuts (s : View) : View :=
  s.filter fun k ↦ ∀ i ∈ s, ∀ j ∈ s, i < k → k ≤ j → i ∈ g.past j

theorem has_cut (h : s.Nonempty) : (g.cuts s).Nonempty := by
  refine ⟨s.min' h, Finset.mem_filter.mpr ⟨s.min'_mem h, ?_⟩⟩
  exact fun i hi _ _ hlt ↦ ((s.min'_le i hi).not_gt hlt).elim

def cut (s : View) : Nat :=
  if h : s.Nonempty then (g.cuts s).max' (g.has_cut h) else 0

def prior (s : View) : View := s.filter (· < g.cut s)

def batch (s : View) : View := s.filter (g.cut s ≤ ·)

theorem cut_mem (hs : s.Nonempty) : g.cut s ∈ g.cuts s := by
  rw [cut, dite_eq_left hs]
  exact Finset.max'_mem _ _

theorem prior_lt (hs : s.Nonempty) : g.prior s ⊂ s := by
  refine ⟨Finset.filter_subset _ _, fun h ↦ ?_⟩
  have hh := h (Finset.mem_filter.mp (g.cut_mem hs)).1
  exact lt_irrefl _ (Finset.mem_filter.mp hh).2

theorem batch_sub (s : View) : g.batch s ⊆ s := Finset.filter_subset _ _

theorem prior_closed (hc : g.Closed s) : g.Closed (g.prior s) := by
  intro i hi j hj
  obtain ⟨his, hil⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hc _ his hj, (g.ranked hj).trans hil⟩

theorem partition (s : View) : g.prior s ∪ g.batch s = s := by
  ext i
  by_cases h : i < g.cut s
  · simp [prior, batch, h, h.not_ge]
  · simp [prior, batch, h, le_of_not_gt h]

theorem before_batch (hi : i ∈ g.prior s) (hj : j ∈ g.batch s) : i ∈ g.past j := by
  obtain ⟨his, hil⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjs, hjl⟩ := Finset.mem_filter.mp hj
  exact (Finset.mem_filter.mp (g.cut_mem ⟨i, his⟩)).2 i his j hjs hil hjl

theorem cut_event (i : Nat) : g.cut (g.atEvent i) = i := by
  have h : (g.atEvent i).Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
  have hcut : i ∈ g.cuts (g.atEvent i) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ?_⟩
    intro a ha b hb hal hbl
    have hbi : b ≤ i := g.max_event i h ▸ Finset.le_max' _ b hb
    rw [le_antisymm hbi hbl]
    exact (Finset.mem_insert.mp ha).resolve_left hal.ne
  refine le_antisymm ?_ ?_
  · have hs := (Finset.mem_filter.mp (g.cut_mem h)).1
    exact (Finset.le_max' _ _ hs).trans_eq (g.max_event i h)
  · rw [cut, dite_eq_left h]
    exact Finset.le_max' _ _ hcut

@[simp] theorem prior_event (i : Nat) : g.prior (g.atEvent i) = g.past i := by
  ext k
  rw [prior, Finset.mem_filter, cut_event, atEvent, Finset.mem_insert]
  exact ⟨fun h ↦ h.1.resolve_left h.2.ne, fun h ↦ ⟨.inr h, g.ranked h⟩⟩

@[simp] theorem batch_event (i : Nat) : g.batch (g.atEvent i) = {i} := by
  ext k
  rw [batch, Finset.mem_filter, cut_event, atEvent, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1.resolve_right (fun p ↦ (g.ranked p).not_ge h.2),
    fun e ↦ ⟨.inl e, e.ge⟩⟩

def Fork (s : View) : Prop := s.Nonempty ∧ ∀ i ∈ s, s ≠ g.atEvent i

theorem fork_of_concurrent {a b : Nat} (hab : a ∉ g.past b) (hba : b ∉ g.past a)
    (hne : a ≠ b) : g.Fork (g.atEvent a ∪ g.atEvent b) := by
  have ha : a ∈ g.atEvent a ∪ g.atEvent b := by simp [atEvent]
  have hb : b ∈ g.atEvent a ∪ g.atEvent b := by simp [atEvent]
  refine ⟨⟨a, ha⟩, fun i hi he ↦ ?_⟩
  rw [he] at ha hb
  have impossible {x y : Nat} (n : x ≠ y) (h : x ∉ g.past y) (hx : x ∈ g.atEvent i)
      (hy : i ∈ g.atEvent y) : False := by
    have hc := g.event_closed y
    exact h ((Finset.mem_insert.mp (g.event_subset hc hy hx)).resolve_left n)
  exact (Finset.mem_union.mp hi).elim (impossible hne.symm hba hb) (impossible hne hab ha)

end DAG
end Proofs.BeeKEM

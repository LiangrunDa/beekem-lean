module

public import Proofs.BeeKEMVariants.D1.Simulation.ProbeMachineLayout

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

variable {d k s q c : ℕ} {A V X : Type}

variable {P R : Type}

structure Cached (d k : ℕ) (A V X P : Type) where
  base : A → V
  code : X → Instruction A V X
  load : Bits d → List X
  query : Row d k → Bits k → P → X

namespace Cached

variable [DecidableEq A] (m : Cached d k A V X P)

def Uses (s q : ℕ) (goal : Test d k) : Prop :=
  ∀ y : Bits d, ∃ (mem : A → V) (saved : P) (edits : List (List A)),
    Updates m.code (m.load y) m.base mem edits ∧ (Updates.touched edits).card ≤ s ∧
      ∀ f b, ∃ o, Run m.code (m.code (m.query f b saved)) mem o ∧
        (o.answer = true ↔ goal y f b) ∧ (o.answer = true → o.reads.length ≤ q)

section Add
variable (R : Type) [DecidableEq R] [Fintype R]

def charge (u : Finset A) : Finset (A ⊕ R) :=
  u.image Sum.inl ∪ Finset.univ.image Sum.inr

theorem external (u : Finset A) (a : A) : Sum.inl a ∈ charge R u ↔ a ∈ u := by
  simp [charge]

theorem privateWord (u : Finset A) (r : R) : Sum.inr r ∈ charge R u := by
  simp [charge]

theorem charge_size (u : Finset A) : (charge R u).card ≤ u.card + Fintype.card R := by
  unfold charge
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans (by simp)))

end Add

variable {m} {goal : Test d k}

noncomputable def Uses.layout [Fintype R] (h : m.Uses s q goal) (encode : P ↪ (R → V))
    (truth : ∀ y f b, goal y f b ↔ matchesAt y f b) :
    Layout d k (s + Fintype.card R) (q + Fintype.card R) (A ⊕ R) V := by
  classical
  unfold Uses at h
  choose mem saved edits update cap test using h
  choose out run correct short using test
  have yes (y : Bits d) (f : Row d k) : (out y f (labels y f)).answer = true :=
    (correct _ _ _).mpr ((truth _ _ _).mpr (positive y f))
  let zero : Bits d := fun _ ↦ false
  exact {
    base := Sum.elim m.base (encode (saved zero))
    after := fun y ↦ Sum.elim (mem y) (encode (saved y))
    writes := fun y ↦ charge R (Updates.touched (edits y))
    small := fun y ↦ (charge_size R _).trans (Nat.add_le_add_right (cap y) _)
    old := by
      intro y i fresh
      cases i with
      | inl a => exact (update y).old a (fun ha ↦ fresh ((external R _ a).mpr ha))
      | inr r => exact (fresh (privateWord R _ r)).elim
    reads := fun y f ↦ charge R (out y f (labels y f)).initial
    short := fun y f ↦ (charge_size R _).trans (Nat.add_le_add_right
      ((run y f _).short.trans (short _ _ _ (yes y f))) _)
    agree := by
      intro y f z same j
      let b := labels y f
      have cached : saved y = saved z := encode.injective (funext fun i ↦
        same (.inr i) (privateWord R _ i))
      have other := run z f b
      rw [← cached] at other
      have equality (a : A) (ha : a ∈ (out y f b).initial) : mem y a = mem z a :=
        same (.inl a) ((external R _ a).mpr ha)
      have playback := (run y f b).replay other equality
      have accepted := (correct z f b).mp (playback.1.symm.trans (yes y f))
      exact (((truth _ _ _).mp accepted) j).symm
  }

theorem capacity [Fintype P] [Fintype R] [Fintype V] (encode : P ↪ (R → V)) :
    Fintype.card P ≤ Fintype.card V ^ Fintype.card R := by
  classical
  simpa using Fintype.card_le_of_injective encode encode.injective

omit [DecidableEq A] in

theorem pointers [Fintype A] [Fintype R] [Fintype V] (p : ℕ)
    (encode : (Fin p → A) ↪ (R → V)) :
    Fintype.card A ^ p ≤ Fintype.card V ^ Fintype.card R := by
  simpa using capacity encode

end Cached

end BeeKEMVariants.Dynamic.Probe

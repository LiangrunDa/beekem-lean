module

public import Proofs.BeeKEMVariants.D1.Simulation.ProbeMachineRegisters

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

variable {d k s q c : ℕ} {A V X : Type}

namespace Banks

open Cached

variable {P R : Type} {K : P → Type} [DecidableEq A]
    (bank : (j : P) → Machine d k A V (K j)) (pick : Bits d → P)

def Uses (s q : ℕ) (goal : Test d k) : Prop :=
  ∀ y : Bits d, ∃ (mem : A → V) (edits : List (List A)),
    let m := bank (pick y)
    Updates m.code (m.load y) m.base mem edits ∧ (Updates.touched edits).card ≤ s ∧
      ∀ f b, ∃ o, Run m.code (m.code (m.query f b)) mem o ∧
        (o.answer = true ↔ goal y f b) ∧ (o.answer = true → o.reads.length ≤ q)

variable {bank pick} {goal : Test d k}

noncomputable def Uses.layout [Fintype R] (h : Uses bank pick s q goal) (encode : P ↪ (R → V))
    (truth : ∀ y f b, goal y f b ↔ matchesAt y f b) :
    Layout d k (s + Fintype.card R) (q + Fintype.card R) (A ⊕ R) V := by
  classical
  unfold Uses at h
  dsimp only at h
  choose mem edits update cap test using h
  choose out run correct short using test
  have yes (y : Bits d) (f : Row d k) : (out y f (labels y f)).answer = true :=
    (correct _ _ _).mpr ((truth _ _ _).mpr (positive y f))
  let j₀ := pick (fun _ ↦ false)
  let norm := fun (j : P) (a : A) ↦ Equiv.swap ((bank j).base a) ((bank j₀).base a)
  exact {
    base := Sum.elim (bank j₀).base (encode j₀)
    after := fun y ↦ Sum.elim (fun a ↦ norm (pick y) a (mem y a)) (encode (pick y))
    writes := fun y ↦ charge R (Updates.touched (edits y))
    small := fun y ↦ (charge_size R _).trans (Nat.add_le_add_right (cap y) _)
    old := by
      intro y i fresh
      cases i with
      | inl a =>
        have eq := (update y).old a (fun hit ↦ fresh ((external R _ a).mpr hit))
        change norm (pick y) a (mem y a) = (bank j₀).base a
        rw [eq]
        exact Equiv.swap_apply_left _ _
      | inr r => exact (fresh (privateWord R _ r)).elim
    reads := fun y f ↦ charge R (out y f (labels y f)).initial
    short := fun y f ↦ (charge_size R _).trans (Nat.add_le_add_right
      ((run y f _).short.trans (short _ _ _ (yes y f))) _)
    agree := by
      intro y f z same j
      let b := labels y f
      have common : pick y = pick z := encode.injective (funext fun i ↦
        same (.inr i) (privateWord R _ i))
      have other := run z f b
      rw [← common] at other
      have equality (a : A) (ha : a ∈ (out y f b).initial) : mem y a = mem z a := by
        have pairwise : norm (pick y) a (mem y a) = norm (pick z) a (mem z a) :=
          same (.inl a) ((external R _ a).mpr ha)
        rw [← common] at pairwise
        exact (norm (pick y) a).injective pairwise
      have playback := (run y f b).replay other equality
      have accepted := (correct z f b).mp (playback.1.symm.trans (yes y f))
      exact (((truth _ _ _).mp accepted) j).symm
  }

end Banks

end BeeKEMVariants.Dynamic.Probe

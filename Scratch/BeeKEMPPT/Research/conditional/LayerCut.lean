import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Basic

namespace BeeKEM.Research.LayerCut

variable {E : Type} (M B C : ℕ → E → Prop)

def live : ℕ → Prop
  | 0 => False
  | n + 1 =>
    ∃ e, M (n + 1) e ∧ ¬ C (n + 1) e ∧ (B (n + 1) e ∨ live n)

def gate (t l : ℕ) (e : E) : Prop :=
  (l = t ∧ M l e) ∨ (t < l ∧ B l e)

def covers (d t : ℕ) : Prop :=
  ∀ l, 0 < l → l ≤ d → ∀ e, gate M B t l e → C l e

theorem blocked_iff (sub : ∀ l e, B l e → M l e) (d : ℕ) :
    ¬ live M B C d ↔ ∃ t ≤ d, covers M B C d t := by
  induction d with
  | zero =>
    constructor
    · exact fun _ ↦ ⟨0, le_rfl, fun l hl hu ↦ (Nat.not_lt_of_ge hu hl).elim⟩
    · simp [live]
  | succ d ih =>
    rw [live]
    constructor
    · intro no
      by_cases all : ∀ e, M (d+1) e → C (d+1) e
      · refine ⟨d+1, le_rfl, ?_⟩
        intro l _ hu e h
        rcases h with ⟨rfl, hm⟩ | ⟨ht, _⟩
        · exact all e hm
        · exact (Nat.not_lt_of_ge hu ht).elim
      have prev : ¬ live M B C d := by
        intro hp
        apply all
        intro e hm
        by_contra hc
        exact no ⟨e, hm, hc, .inr hp⟩
      obtain ⟨t, ht, cov⟩ := ih.mp prev
      refine ⟨t, Nat.le_succ_of_le ht, ?_⟩
      intro l hl hu e h
      by_cases htop : l = d + 1
      · subst l
        rcases h with ⟨hbad, _⟩ | ⟨_, hb⟩
        · omega
        · by_contra hc
          exact no ⟨e, sub _ _ hb, hc, .inl hb⟩
      · exact cov l hl (by omega) e h
    · rintro ⟨t, ht, cov⟩ ⟨e, hm, hc, hb | prev⟩
      · apply hc
        apply cov (d+1) (Nat.succ_pos _) le_rfl e
        by_cases h : t = d + 1
        · exact .inl ⟨h.symm, hm⟩
        · exact .inr ⟨by omega, hb⟩
      · by_cases h : t = d + 1
        · exact hc (cov (d+1) (Nat.succ_pos _) le_rfl e (.inl ⟨h.symm, hm⟩))
        · exact (ih.mpr ⟨t, by omega,
            fun l hl hu ↦ cov l hl (Nat.le_succ_of_le hu)⟩) prev

theorem gate_blocks (sub : ∀ l e, B l e → M l e) {d t : ℕ} (ht : t ≤ d) :
    ¬ live M B (gate M B t) d :=
  (blocked_iff M B (gate M B t) sub d).mpr ⟨t, ht, fun _ _ _ _ h ↦ h⟩

#print axioms blocked_iff
#print axioms gate_blocks

end BeeKEM.Research.LayerCut

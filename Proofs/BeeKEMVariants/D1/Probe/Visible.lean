module

public import Proofs.BeeKEMVariants.D1.Probe.Stamp

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}

variable [Fintype A] [DecidableEq A] [NeZero L] (m : Layout d k s q A V)

def visible (h : A → Fin L) (y : Bits d) :=
  (m.writes y).filter fun a ↦ h a = 0

def palette (L : ℕ) [NeZero L] (y : Bits d) (f : Row d k) :=
  samples L (m.reads y f) (m.writes y)

noncomputable def label (h : A → Fin L) (y : Bits d) :=
  stamp q (visible m h y) (m.after y)

theorem few_visible {h : A → Fin L} {y : Bits d}
    (enough : 0 < (accepted (palette m L) h y).card) :
    (visible m h y).card ≤ q := by
  obtain ⟨f,hf⟩ := card_pos.mp enough
  have showIn := (sampled (mem_filter.mp hf).2).2
  apply le_trans _ (m.short y f)
  exact card_le_card fun a ha ↦ showIn a (mem_filter.mp ha).1 (mem_filter.mp ha).2

omit [Fintype A] [DecidableEq A] in
theorem compare_stamps {t : ℕ} {h : A → Fin L} {y z : Bits d}
    (sy : (visible m h y).card ≤ t) (sz : (visible m h z).card ≤ t)
    (eq : stamp t (visible m h y) (m.after y) = stamp t (visible m h z) (m.after z)) (a : A) (ha : h a = 0) :
    m.after y a = m.after z a := by
  have e (u : V) : (a ∈ m.writes y ∧ m.after y a = u) ↔
      (a ∈ m.writes z ∧ m.after z a = u) := by
    have p := contains (v := m.after y) sy a u
    change (∃ i, stamp t (visible m h y) (m.after y) i = some (a,u)) ↔ _ at p
    rw [eq,contains sz a u] at p
    simpa [visible,ha] using p.symm
  by_cases hy : a ∈ m.writes y
  · exact ((e _).mp ⟨hy,rfl⟩).2.symm
  have hz : a ∉ m.writes z := fun hz ↦ hy ((e _).mpr ⟨hz,rfl⟩).1
  rw [m.old _ _ hy,m.old _ _ hz]

omit [Fintype A] [DecidableEq A] in
theorem same_values {h : A → Fin L} {y z : Bits d}
    (sy : (visible m h y).card ≤ q) (sz : (visible m h z).card ≤ q)
    (eq : label m h y = label m h z) (a : A) (ha : h a = 0) :
    m.after y a = m.after z a :=
  compare_stamps m sy sz eq a ha

end BeeKEMVariants.Dynamic.Probe

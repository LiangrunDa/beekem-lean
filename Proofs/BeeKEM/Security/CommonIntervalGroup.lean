module

public import Proofs.BeeKEM.Security.CommonIntervalShareFamily
public import Proofs.BeeKEM.Security.CommonIntervalWave

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open CoveringArray (Agrees)
open Neighborhood (Sub)

structure Grouping (m q : Nat) where
  initial : User m → Bool
  tag : Slot q → Bool ⊕ Slot q

namespace Grouping

variable {m q k d L : Nat} {t : Transcript (User m)} {use : Access m}
    {i j : Slot q} {s : Finset (Slot q)} {v x : Slot q → Bool}

def mask (G : Grouping m q) (v : Slot q → Bool) : Mask m q :=
  ⟨G.initial, Sum.elim id v ∘ G.tag⟩

def template (F : Fin L → Grouping m q) (pos : 0 < L) : Template m q L (q+1) :=
  ⟨fun b ↦ (F b).mask, ⟨0, pos⟩⟩

theorem wired (F : Fin L → Grouping m q) (pos : 0 < L) : (template F pos).Wired := by
  rintro b (a | i)
  · exact ⟨0, fun _ _ _ ↦ rfl⟩
  cases eq : (F b).tag i with
  | inl c =>
    exact ⟨0, fun _ _ _ ↦ by simp only [template, Neighborhood.value, mask, Function.comp_apply, eq, Sum.elim_inr, Sum.elim_inl]⟩
  | inr j =>
    refine ⟨j, fun _ _ same ↦ ?_⟩
    simp only [template, Neighborhood.value, mask, Function.comp_apply, eq, Sum.elim_inr, same]

def extend (s : Finset (Slot q)) (v x : Slot q → Bool) (a : Slot q) : Bool :=
  if a ∈ s then v a else x a

def lo (s : Finset (Slot q)) (v : Slot q → Bool) := extend s v (fun _ ↦ false)
def hi (s : Finset (Slot q)) (v : Slot q → Bool) := extend s v (fun _ ↦ true)

theorem compatible (s : Finset (Slot q)) (v x : Slot q → Bool) : Agrees s v (extend s v x) :=
  fun _ h ↦ ite_eq_left h

variable {G : Grouping m q}

theorem mono (G : Grouping m q) (le : ∀ a, v a = true → x a = true) :
    Sub (G.mask v) (G.mask x) := by
  refine ⟨fun _ h ↦ h, fun i ↦ ?_⟩
  simp only [mask, Function.comp_apply]
  cases G.tag i with
  | inl => exact id
  | inr a => exact le a

theorem bounds (G : Grouping m q) (ok : Agrees s v x) :
    Sub (G.mask (lo s v)) (G.mask x) ∧ Sub (G.mask x) (G.mask (hi s v)) := by
  constructor
  · apply mono
    intro a on
    by_cases ha : a ∈ s
    · rw [ok a ha]
      simpa only [lo, extend, ite_eq_left ha] using on
    simp [lo, extend, ha] at on
  · apply mono
    intro a on
    by_cases ha : a ∈ s
    · simp [hi, extend, ha, ← ok a ha, on]
    simp [hi, extend, ha]

theorem same (v : Slot q → Bool) (eq : G.tag i = G.tag j) :
    (G.mask v).row i = (G.mask v).row j :=
  congrArg (Sum.elim id v) eq

theorem apart (s : Finset (Slot q)) (v : Slot q → Bool) (diff : G.tag i ≠ G.tag j) :
    ∃ x, Agrees s v x ∧ (G.mask x).row i = (G.mask (hi s v)).row i ∧
      (G.mask x).row j = (G.mask (lo s v)).row j := by
  refine ⟨_, compatible s v (fun a ↦ decide (G.tag i = .inr a)), ?_, ?_⟩
  · cases eq : G.tag i <;> simp [mask, eq, hi, extend]
  · cases eq : G.tag j with
    | inl => simp [mask, eq]
    | inr a =>
      rw [eq] at diff
      simp [mask, eq, lo, extend, diff]

def Stable (G : Grouping m q) (k : Nat) (use : Access m) (t : Transcript (User m))
    (s : Finset (Slot q)) (v : Slot q → Bool) : Prop :=
  ValidMask use k t (G.mask (lo s v)) ∧ ValidMask use k t (G.mask (hi s v)) ∧
    ∀ i, (G.mask (hi s v)).row i = true → ∀ j, RosterRow t.dag t.log i j →
      (G.mask (lo s v)).row j = true ∨ G.tag i = G.tag j

theorem stable_iff :
    G.Stable k use t s v ↔ ∀ x, Agrees s v x → ValidMask use k t (G.mask x) := by
  constructor
  · rintro ⟨low, high, crossing⟩ y agree
    obtain ⟨below, above⟩ := G.bounds agree
    refine ⟨fun a asked ↦ below.2 _ (low.1 a asked), ?_, high.2.2.down above.1 above.2⟩
    intro i active
    refine ⟨(high.2.1 i (above.2 _ active)).1, ?_⟩
    intro j edge
    rcases crossing i (above.2 _ active) j edge with yes | eq
    · exact below.2 j yes
    exact (same y eq).symm.trans active
  · intro all
    refine ⟨all _ (compatible s v (fun _ ↦ false)), all _ (compatible s v (fun _ ↦ true)), fun i active j edge ↦ ?_⟩
    apply or_iff_not_imp_right.mpr
    intro diff
    obtain ⟨y, agree, first, last⟩ := apart s v diff
    exact last.symm.trans (((all y agree).2.1 i (first.trans active)).2 j edge)

theorem works_iff {F : Fin L → Grouping m q} {pos : 0 < L} {b : Fin L} :
    (template F pos).Works k use t d b ↔
      ∃ s v, s.card ≤ d ∧ (F b).Stable k use t s v := by
  simp only [Template.Works, template, stable_iff]

end Grouping
end Proofs.BeeKEM.Security.Live.Wide.Select.Common

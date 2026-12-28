module

public import Proofs.BeeKEM.Security.CommonIntervalClip

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

variable {m q k cut : Nat} {t : Transcript (User m)} {use : Access m}
    {mark : User m → Bool} {N : Mask m q} {i : Slot q}

abbrev RowCode (q : Nat) := Option (Slot q) → Option (Slot q) → Bool

namespace RowCode

theorem card (q : Nat) : Fintype.card (RowCode q) = 2^((q+2)^2) := by
  simp only [RowCode, Slot, Fintype.card_fun, Fintype.card_bool, Fintype.card_option,
    Fintype.card_fin, ← pow_mul, sq]

def build (q : Nat) (mark : User m → Bool) (cut k : Nat) (use : Access m)
    (t : Transcript (User m)) : RowCode q
  | none, none => decide ((∀ b, mark b = true → (greatest q k t).initial b = true) ∧
      ∀ l : Slot q, target use t.log l = true → cut ≤ l.val)
  | none, some l => target use t.log l
  | some l, none => decide (cut ≤ l.val → (greatest q k t).row l = true ∧
      (∀ b, Scan.rosterLeaf t.dag t.log l b = true → mark b = true) ∧
      ∀ j, Scan.rosterRow t.dag t.log l j = true → cut ≤ j.val)
  | some l, some j => decide (cut ≤ l.val) && Scan.rosterRow t.dag t.log l j

def test (s : RowCode q) (v : Slot q → Bool) : Bool :=
  decide (s none none = true ∧
    (∀ l, s none (some l) = true → v l = true) ∧
    ∀ l, v l = true → s (some l) none = true ∧
      ∀ j, s (some l) (some j) = true → v j = true)

theorem row :
    (restrict mark cut N).row i = true ↔ cut ≤ i.val ∧ N.row i = true := by
  by_cases old : i.val < cut
  · simp [restrict, old, old.not_ge]
  simp [restrict, old, Nat.le_of_not_gt old]

theorem valid :
    test (build q mark cut k use t) N.row = true ↔
      ValidMask use k t (restrict mark cut N) := by
  rw [test, decide_eq_true_eq]
  simp only [RowCode.build, decide_eq_true_eq, target_iff, Scan.rosterLeaf_iff,
    Scan.rosterRow_iff, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨first, issued⟩, mandatory, deps⟩
    refine ⟨fun l need ↦ row.mpr ⟨issued l need, mandatory l need⟩, ?_, ?_⟩
    · intro l used
      obtain ⟨later, active⟩ := row.mp used
      obtain ⟨allowed, prior⟩ := deps l active
      exact ⟨(allowed later).2.1, fun j edge ↦
        row.mpr ⟨(allowed later).2.2 j edge, prior j ⟨later, edge⟩⟩⟩
    · apply (greatest_wallet q k t).down first
      intro l used
      obtain ⟨later, active⟩ := row.mp used
      exact ((deps l active).1 later).1
  · intro ok
    have upper := (valid_iff_range.mp ok).2.2
    refine ⟨⟨upper.1, fun l need ↦ (row.mp (ok.1 l need)).1⟩,
      fun l need ↦ (row.mp (ok.1 l need)).2, fun l active ↦ ⟨?_, ?_⟩⟩
    · intro later
      have used : (restrict mark cut N).row l = true := row.mpr ⟨later, active⟩
      exact ⟨upper.2 l used, (ok.2.1 l used).1, fun j dep ↦
        (row.mp ((ok.2.1 l used).2 j dep)).1⟩
    · exact fun j dep ↦
        (row.mp ((ok.2.1 l (row.mpr ⟨dep.1, active⟩)).2 j dep.2)).2

def pull (s : RowCode q) (key : Grouping.Labels q) : RowCode q
  | none, none => s none none
  | none, some i => decide (∃ j, key j = i ∧ s none (some j) = true)
  | some i, none => decide (∀ j, key j = i → s (some j) none = true)
  | some i, some j => decide (∃ l r, key l = i ∧ key r = j ∧ s (some l) (some r) = true)

theorem pull_test (s : RowCode q) (key : Grouping.Labels q) (v : Slot q → Bool) :
    test (pull s key) v = test s (v ∘ key) := by
  rw [Bool.eq_iff_iff]
  simp only [test, pull, decide_eq_true_eq, Function.comp_apply]
  constructor
  · rintro ⟨fixed, yes, dep⟩
    exact ⟨fixed, fun i h ↦ yes _ ⟨i, rfl, h⟩, fun i active ↦
      ⟨(dep _ active).1 i rfl, fun j edge ↦ (dep _ active).2 _ ⟨i, j, rfl, rfl, edge⟩⟩⟩
  · rintro ⟨fixed, yes, dep⟩
    refine ⟨fixed, ?_, fun i active ↦ ⟨?_, ?_⟩⟩
    · rintro _ ⟨j, rfl, need⟩
      exact yes j need
    · rintro j rfl
      exact (dep j active).1
    · rintro _ ⟨l, r, rfl, rfl, edge⟩
      exact (dep l active).2 r edge

end RowCode

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

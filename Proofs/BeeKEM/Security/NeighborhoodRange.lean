module

public import Proofs.BeeKEM.Security.NeighborhoodMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L R : Nat}

variable (C : Menu m q L) (R : Nat) (i : Slot q) (M : Mask m q)

def Near (test : Mask m q → Prop) : Prop :=
  ∃ T : Mask m q, T.row i = true ∧ (∃ r, distance (C.mask i r) T ≤ R) ∧ test T

theorem near_iff (test : Mask m q → Prop) :
    Near C R i test ↔ ∃ a, test ((expand C R).mask i a) := by
  constructor
  · rintro ⟨T, active, few, ok⟩
    obtain ⟨a, rfl⟩ := (range i C R T).mpr ⟨active, few⟩
    exact ⟨a, ok⟩
  · rintro ⟨a, ok⟩
    have pair := (range i C R _).mp ⟨a, rfl⟩
    exact ⟨_, pair.1, pair.2, ok⟩

theorem near_mono {test test' : Mask m q → Prop} {R' : Nat} (larger : R ≤ R')
    (hi : ∀ T, test T → test' T) (ok : Near C R i test) : Near C R' i test' := by
  obtain ⟨T, active, ⟨r,le⟩, proof⟩ := ok
  exact ⟨T, active, ⟨r, le.trans larger⟩, hi _ proof⟩

def target (m q : Nat) : Menu m q 1 where
  mask a _ := ⟨fun _ ↦ false, fun j ↦ decide (j = a)⟩
  active _ _ := by simp
  fallback := 0

def all (m q : Nat) : Menu m q 1 where
  mask _ _ := ⟨fun _ ↦ true, fun _ ↦ true⟩
  active _ _ := rfl
  fallback := 0

def extra : Finset (Coord m q) := Finset.univ.filter (fun a ↦ a ≠ .inr i ∧ value M a = true)

def retained : Finset (Coord m q) := Finset.univ.filter (fun a ↦ value M a = false)

theorem from_target (r : Fin 1) (act : M.row i = true) :
    distance ((target m q).mask i r) M = (extra i M).card := by
  unfold distance
  congr 1
  ext a
  simp only [mem_delta, extra, Finset.mem_filter, Finset.mem_univ, true_and]
  cases a with
  | inl u => simp [target, value]
  | inr j =>
    by_cases eq : j = i
    · subst j; simp [target, value, act]
    · simp [target, value, eq]

theorem from_all (r : Fin 1) :
    distance ((all m q).mask i r) M = (retained M).card := by
  unfold distance
  congr 1
  ext a
  simp only [mem_delta, retained, Finset.mem_filter, Finset.mem_univ, true_and]
  cases a <;> simp [value, all]

theorem target_iff (test : Mask m q → Prop) :
    Near (target m q) R i test ↔
      ∃ T : Mask m q, T.row i = true ∧ (extra i T).card ≤ R ∧ test T := by
  constructor
  · rintro ⟨T, act, ⟨r, le⟩, ok⟩
    exact ⟨T, act, (from_target i T r act) ▸ le, ok⟩
  · rintro ⟨T, act, le, ok⟩
    exact ⟨T, act, ⟨0, (from_target i T 0 act).trans_le le⟩, ok⟩

theorem all_iff (test : Mask m q → Prop) :
    Near (all m q) R i test ↔
      ∃ T : Mask m q, T.row i = true ∧ (retained T).card ≤ R ∧ test T := by
  simp only [Near, from_all, exists_const]

theorem full_radius : distance (C.mask i C.fallback) M ≤ (m+1)+(q+1) := by
  refine (Finset.card_le_univ _).trans ?_
  simp [Coord, User, Slot]

theorem complete (test : Mask m q → Prop) :
    Near C ((m+1)+(q+1)) i test ↔ ∃ T : Mask m q, T.row i = true ∧ test T := by
  constructor
  · rintro ⟨T, act, _, ok⟩
    exact ⟨T, act, ok⟩
  · rintro ⟨T, act, ok⟩
    exact ⟨T, act, ⟨C.fallback, full_radius C i T⟩, ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood

module

public import Proofs.BeeKEM.Security.NeighborhoodCodes

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L R : Nat}

variable (M N : Mask m q) (i : Slot q) (s : Finset (Coord m q))

def value : Coord m q → Bool := Sum.elim M.initial M.row

def delta : Finset (Coord m q) := Finset.univ.filter (fun a ↦ value M a ≠ value N a)

def distance : Nat := (delta M N).card

theorem mem_delta (a : Coord m q) : a ∈ delta M N ↔ value M a ≠ value N a := by
  simp [delta]

theorem distance_symm : distance M N = distance N M := by
  unfold distance
  congr 1
  ext a
  simp only [mem_delta, ne_comm]

theorem distance_self : distance M M = 0 := by simp [distance, delta]

theorem triangle (T : Mask m q) : distance M T ≤ distance M N + distance N T := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le (delta M N) (delta N T))
  intro a ha
  simp only [Finset.mem_union, mem_delta] at ha ⊢
  exact or_iff_not_imp_left.mpr fun same eq ↦ ha ((not_not.mp same).trans eq)

def flip : Mask m q where
  initial u := if Sum.inl u ∈ s then !(M.initial u) else M.initial u
  row j := if j = i then true else if Sum.inr j ∈ s then !(M.row j) else M.row j

theorem flip_active : (flip M i s).row i = true := by simp [flip]

theorem flip_le (active : M.row i = true) : distance M (flip M i s) ≤ s.card := by
  apply Finset.card_le_card
  intro a ha
  rw [mem_delta] at ha
  by_contra out
  apply ha
  cases a with
  | inl u => simp [value, flip, out]
  | inr j =>
    by_cases eq : j = i
    · subst j; simp [value, flip, active]
    · simp [value, flip, eq, out]

theorem flip_delta (active : N.row i = true) : flip M i (delta M N) = N := by
  have change (a : Coord m q) :
      (if a ∈ delta M N then !(value M a) else value M a) = value N a := by
    simp only [mem_delta]
    cases value M a <;> cases value N a <;> decide
  have hin : (flip M i (delta M N)).initial = N.initial :=
    funext fun u ↦ change (.inl u)
  have hr : (flip M i (delta M N)).row = N.row := by
    funext j
    by_cases eq : j = i
    · subst j; exact (flip_active _ _ _).trans active.symm
    · simp only [flip, ite_eq_right eq]
      exact change (.inr j)
  exact (congrArg₂ Mask.mk hin hr)

variable (C : Menu m q L) (R : Nat)

def expand : Menu m q (L * size m q R) where
  mask j a :=
    let p := finProdFinEquiv.symm a
    flip (C.mask j p.1) j (changes m q R p.2)
  active _ _ := flip_active _ _ _
  fallback := finProdFinEquiv (C.fallback, ⟨0, positive m q R⟩)

theorem range (T : Mask m q) :
    (∃ a, (expand C R).mask i a = T) ↔
      T.row i = true ∧ ∃ r, distance (C.mask i r) T ≤ R := by
  constructor
  · rintro ⟨a, rfl⟩
    let p := finProdFinEquiv.symm a
    exact ⟨(expand C R).active i a, p.1, (flip_le _ i _ (C.active i p.1)).trans (card_changes p.2)⟩
  · rintro ⟨active, r, le⟩
    obtain ⟨c, eq⟩ := code (delta (C.mask i r) T) (R := R) le
    refine ⟨finProdFinEquiv (r,c), ?_⟩
    simp only [expand, Equiv.symm_apply_apply, eq, flip_delta _ _ i active]

end Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood

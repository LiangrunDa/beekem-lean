module

public import Proofs.BeeKEM.Security.NeighborhoodLargest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L R : Nat}

variable {M N T : Mask m q} {g : DAG} {qs : List (Query (User m))}
    {k c : Nat} {i : Slot q}

def merge (M N : Mask m q) : Mask m q :=
  ⟨fun b ↦ M.initial b || N.initial b, fun j ↦ M.row j || N.row j⟩

def inter (M N : Mask m q) : Mask m q :=
  ⟨fun b ↦ M.initial b && N.initial b, fun j ↦ M.row j && N.row j⟩

private theorem either {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by simp
private theorem both {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by simp

theorem merge_required (a : M.Required g qs) (b : N.Required g qs) :
    (merge M N).Required g qs := by
  intro j marked
  rcases either.mp marked with h | h
  · exact ⟨fun u hu ↦ either.mpr (.inl ((a j h).1 u hu)),
      fun p hp ↦ either.mpr (.inl ((a j h).2 p hp))⟩
  · exact ⟨fun u hu ↦ either.mpr (.inr ((b j h).1 u hu)),
      fun p hp ↦ either.mpr (.inr ((b j h).2 p hp))⟩

theorem inter_required (a : M.Required g qs) (b : N.Required g qs) :
    (inter M N).Required g qs := by
  intro j marked
  obtain ⟨x, y⟩ := both.mp marked
  exact ⟨fun u hu ↦ both.mpr ⟨(a j x).1 u hu, (b j y).1 u hu⟩,
    fun p hp ↦ both.mpr ⟨(a j x).2 p hp, (b j y).2 p hp⟩⟩

def nearest (M : Mask m q) (g : DAG) (qs : List (Query (User m)))
    (i : Slot q) (k c : Nat) : Mask m q :=
  merge (least g qs i) (inter M (largest g qs q k c))

theorem nearest_active :
    (nearest M g qs i k c).row i = true :=
  either.mpr (.inl (least_active g qs i))

theorem nearest_required (closed : M.Required g qs) :
    (nearest M g qs i k c).Required g qs :=
  merge_required (least_required g qs i) (inter_required closed (largest_required g qs q k c))

theorem nearest_timed (ok : (least g qs i).Timed g qs k c) :
    (nearest M g qs i k c).Timed g qs k c := by
  have sub := sub_largest (least_required _ _ _) ok
  suffices h : Sub (nearest M g qs i k c) (largest g qs q k c) from
    h.timed (largest_timed _ _ _ _ _)
  exact ⟨fun u h ↦ (either.mp h).elim (sub.1 u) (fun s ↦ (both.mp s).2),
    fun j h ↦ (either.mp h).elim (sub.2 j) (fun s ↦ (both.mp s).2)⟩

theorem nearest_value (a : Coord m q) :
    value (nearest M g qs i k c) a =
      (value (least g qs i) a || (value M a && value (largest g qs q k c) a)) := by
  cases a <;> rfl

theorem forced (active : T.row i = true) (closed : T.Required g qs) (time : T.Timed g qs k c) :
    delta M (nearest M g qs i k c) ⊆ delta M T := by
  intro a d
  have low : Sub (least g qs i) T := least_subset closed active
  have lower := low.atCoord a
  have upper := (sub_largest closed time).atCoord a
  simp only [mem_delta, nearest_value] at d ⊢
  intro eq
  apply d
  rw [eq]
  cases v : value T a with
  | true => simp [upper v]
  | false =>
    have no : value (least g qs i) a ≠ true := fun h ↦ (by decide : false ≠ true) (v.symm.trans (lower h))
    simp [Bool.eq_false_iff.mpr no]

theorem optimal (active : T.row i = true) (closed : T.Required g qs) (time : T.Timed g qs k c) :
    distance M (nearest M g qs i k c) ≤ distance M T :=
  Finset.card_le_card (forced active closed time)

theorem nearest_iff (closed : M.Required g qs) :
    (∃ T : Mask m q, T.row i = true ∧ distance M T ≤ R ∧ T.Required g qs ∧ T.Timed g qs k c) ↔
    (least g qs i).Timed g qs k c ∧ distance M (nearest M g qs i k c) ≤ R := by
  constructor
  · rintro ⟨T, active, le, req, time⟩
    exact ⟨largest_row.mp ((sub_largest req time).2 i active), (optimal active req time).trans le⟩
  · rintro ⟨ok, le⟩
    exact ⟨_, nearest_active, le, nearest_required closed, nearest_timed ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood

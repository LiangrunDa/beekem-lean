module

public import Proofs.BeeKEM.Security.NeighborhoodRange
public import Proofs.BeeKEM.Security.GeneralSelectLeast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L R : Nat}

variable {M N : Mask m q} {g : DAG} {qs : List (Query (User m))}
    {k c : Nat} {i j : Slot q} {b : User m}

def Sub (M N : Mask m q) : Prop :=
  (∀ u, M.initial u = true → N.initial u = true) ∧ (∀ a, M.row a = true → N.row a = true)

theorem Sub.atCoord (sub : Sub M N) (a : Coord m q) : value M a = true → value N a = true := by
  cases a with
  | inl u => exact sub.1 u
  | inr p => exact sub.2 p

theorem Sub.timed (sub : Sub M N) (top : N.Timed g qs k c) : M.Timed g qs k c :=
  ⟨fun u h ↦ top.1 u (sub.1 u h), fun p h ↦ top.2 p (sub.2 p h)⟩

def largest (g : DAG) (qs : List (Query (User m))) (q k c : Nat) : Mask m q where
  initial := Scan.initial qs k c
  row j := Scan.timed (least g qs j) g qs k c

theorem largest_row : (largest g qs q k c).row j = true ↔ (least g qs j).Timed g qs k c :=
  Scan.timed_iff

theorem largest_initial :
    (largest g qs q k c).initial b = true ↔ Archive.InitialGone qs k c b :=
  Scan.initial_iff

theorem largest_required (g : DAG) (qs : List (Query (User m))) (q k c : Nat) :
    (largest g qs q k c).Required g qs := by
  intro a ha
  have time := largest_row.mp ha
  obtain ⟨init, rows⟩ := least_required g qs a a (least_active _ _ _)
  constructor
  · intro u h
    exact largest_initial.mpr (time.1 u (init u h))
  · intro j h
    have sub : Sub (least g qs j) (least g qs a) :=
      least_subset (least_required _ _ _) (rows j h)
    exact largest_row.mpr (sub.timed time)

theorem largest_timed (g : DAG) (qs : List (Query (User m))) (q k c : Nat) :
    (largest g qs q k c).Timed g qs k c :=
  ⟨fun _ h ↦ largest_initial.mp h, fun a h ↦ (largest_row.mp h).2 a (least_active _ _ _)⟩

theorem sub_largest (required : M.Required g qs) (timed : M.Timed g qs k c) :
    Sub M (largest g qs q k c) := by
  refine ⟨fun u h ↦ largest_initial.mpr (timed.1 u h), ?_⟩
  intro j h
  have sub : Sub (least g qs j) M := least_subset required h
  exact largest_row.mpr (sub.timed timed)

theorem timed_iff_sub (required : M.Required g qs) :
    M.Timed g qs k c ↔ Sub M (largest g qs q k c) :=
  ⟨sub_largest required, fun sub ↦ sub.timed (largest_timed g qs q k c)⟩

theorem possible :
    (∃ T : Mask m q, T.row i = true ∧ T.Required g qs ∧ T.Timed g qs k c) ↔
      (largest g qs q k c).row i = true := by
  constructor
  · rintro ⟨T, active, req, time⟩
    exact (sub_largest req time).2 _ active
  · intro active
    exact ⟨_, active, largest_required g qs q k c, largest_timed g qs q k c⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood

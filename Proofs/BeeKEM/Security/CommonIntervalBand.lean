module

public import Proofs.BeeKEM.Security.CommonIntervalRange

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open Neighborhood (Sub)

variable {m q k : Nat} {t : Transcript (User m)} {use : Access m}
  {x : User m} {i j : Slot q} {M N R : Mask m q}

def independent (t : Transcript (User m)) (M : Mask m q) (j : Slot q) : Bool :=
  (List.finRange (m+1)).all (fun b ↦ !(Scan.rosterLeaf t.dag t.log j b) || M.initial b) &&
  (List.finRange (q+1)).all (fun l ↦ !(Scan.rosterRow t.dag t.log j l) || M.row l)

theorem independent_iff : independent t M j = true ↔
    (∀ b, RosterInitial t.dag t.log j b → M.initial b = true) ∧
      ∀ l, RosterRow t.dag t.log j l → M.row l = true := by
  simp only [independent, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Scan.rosterLeaf_iff,
    Scan.rosterRow_iff, ← imp_iff_not_or]

def ceiling (k : Nat) (t : Transcript (User m)) (M : Mask m q) : Mask m q where
  initial := (greatest q k t).initial
  row j := (greatest q k t).row j && independent t M j

theorem ceiling_row : (ceiling k t M).row j = true ↔
    (greatest q k t).row j = true ∧
      (∀ b, RosterInitial t.dag t.log j b → M.initial b = true) ∧
        ∀ l, RosterRow t.dag t.log j l → M.row l = true := by
  rw [ceiling, Bool.and_eq_true, independent_iff]

theorem ceiling_sub (k : Nat) (t : Transcript (User m)) (M : Mask m q) :
    Sub (ceiling k t M) (greatest q k t) :=
  ⟨fun _ h ↦ h, fun _ h ↦ (ceiling_row.mp h).1⟩

theorem ValidMask.sub_ceiling (ok : ValidMask use k t M) : Sub M (ceiling k t M) := by
  have sub := (valid_iff_range.mp ok).2.2
  exact ⟨sub.1, fun j h ↦ ceiling_row.mpr ⟨sub.2 j h, ok.2.1 j h⟩⟩

theorem valid_between (lower : Sub (least q use t) M)
    (start : Sub M R) (stop : Sub R (ceiling k t M)) : ValidMask use k t R := by
  refine ⟨fun l hit ↦ start.2 _ (lower.2 _ (least_target hit)), ?_, ?_⟩
  · intro l selected
    obtain ⟨_, init, rows⟩ := ceiling_row.mp (stop.2 l selected)
    exact ⟨fun b need ↦ start.1 b (init b need), fun a edge ↦ start.2 a (rows a edge)⟩
  · have sup := ceiling_sub k t M
    exact (greatest_wallet q k t).down (fun b h ↦ sup.1 b (stop.1 b h))
      (fun j h ↦ sup.2 j (stop.2 j h))

theorem ValidMask.between (ok : ValidMask use k t M)
    (start : Sub M R) (stop : Sub R (ceiling k t M)) : ValidMask use k t R :=
  valid_between (valid_iff_range.mp ok).1 start stop

theorem ValidMask.ceiling_valid (ok : ValidMask use k t M) :
    ValidMask use k t (ceiling k t M) :=
  ok.between ok.sub_ceiling ⟨fun _ h ↦ h, fun _ h ↦ h⟩

def Band (use : Access m) (k : Nat) (t : Transcript (User m)) (M N : Mask m q) : Prop :=
  ∀ R, Sub M R → Sub R N → ValidMask use k t R

theorem Band.sub_ceiling (ok : Band use k t M N) (ordered : Sub M N) :
    Sub N (ceiling k t M) := by
  have upper := (valid_iff_range.mp (ok N ordered ⟨fun _ h ↦ h, fun _ h ↦ h⟩)).2.2
  refine ⟨upper.1, ?_⟩
  intro a mark
  let S : Mask m q := ⟨M.initial, fun l ↦ decide (l = a) || M.row l⟩
  have left : Sub M S := ⟨fun _ h ↦ h, fun _ h ↦ (Bool.or_eq_true ..).mpr (.inr h)⟩
  have right : Sub S N := by
    refine ⟨ordered.1, ?_⟩
    intro l h
    rcases (Bool.or_eq_true ..).mp h with eq | old
    · exact (of_decide_eq_true eq).symm ▸ mark
    · exact ordered.2 l old
  obtain ⟨init, rows⟩ := (ok S left right).2.1 a (by simp [S])
  refine ceiling_row.mpr ⟨upper.2 a mark, init, ?_⟩
  intro l edge
  exact ((Bool.or_eq_true ..).mp (rows l edge)).resolve_left fun eq ↦
    edge.lt.ne (of_decide_eq_true eq)

theorem band_iff (ordered : Sub M N) : Band use k t M N ↔
    Sub (least q use t) M ∧ Sub N (ceiling k t M) := by
  constructor
  · intro ok
    exact ⟨(valid_iff_range.mp (ok M ⟨fun _ h ↦ h, fun _ h ↦ h⟩ ordered)).1,
      ok.sub_ceiling ordered⟩
  · rintro ⟨lower, upper⟩ S left right
    exact valid_between lower left
      ⟨fun _ h ↦ upper.1 _ (right.1 _ h), fun _ h ↦ upper.2 _ (right.2 _ h)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common

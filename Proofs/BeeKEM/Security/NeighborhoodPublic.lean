module

public import Proofs.BeeKEM.Security.NeighborhoodNearest
public import Proofs.BeeKEM.Security.GeneralSelectRequiredMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L R : Nat}

variable (C : Menu m q L) (R k : Nat) (i : Slot q) (t : Transcript (User m))

abbrev ReadyAt (T : Mask m q) : Prop :=
  T.Required t.dag t.log ∧ T.Timed t.dag t.log k (i.val+1)

abbrev Possible : Prop := (least t.dag t.log i).Timed t.dag t.log k (i.val+1)

theorem covers_iff :
    (expand C R).CoversRequired k i t ↔ Near C R i (ReadyAt k i t) :=
  (near_iff C R i (ReadyAt k i t)).symm

theorem covers_complete :
    (expand C ((m+1)+(q+1))).CoversRequired k i t ↔ Possible k i t := by
  rw [covers_iff, complete]
  exact least_timed_iff.symm

theorem covers_target :
    (expand (target m q) R).CoversRequired k i t ↔
    Possible k i t ∧ (extra i (least t.dag t.log i)).card ≤ R := by
  rw [covers_iff, target_iff]
  constructor
  · rintro ⟨T, active, small, req, ok⟩
    refine ⟨least_timed req active ok, (Finset.card_le_card ?_).trans small⟩
    have sub : Sub (least t.dag t.log i) T := least_subset req active
    intro a ha
    simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨ha.1, sub.atCoord a ha.2⟩
  · rintro ⟨ok, small⟩
    exact ⟨_, least_active _ _ _, small, least_required _ _ _, ok⟩

theorem covers_all :
    (expand (all m q) R).CoversRequired k i t ↔
    Possible k i t ∧ (retained (largest t.dag t.log q k (i.val+1))).card ≤ R := by
  rw [covers_iff, all_iff]
  constructor
  · rintro ⟨T, active, small, req, ok⟩
    refine ⟨least_timed req active ok, (Finset.card_le_card ?_).trans small⟩
    have sub := sub_largest req ok
    intro a ha
    simp only [retained, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact Bool.eq_false_iff.mpr fun h ↦ (by decide : true ≠ false) ((sub.atCoord a h).symm.trans ha)
  · rintro ⟨ok, small⟩
    exact ⟨_, largest_row.mpr ok, small, largest_required _ _ _ _ _, largest_timed _ _ _ _ _⟩

theorem covers_nearest (closed : ∀ r, (C.mask i r).Required t.dag t.log) :
    (expand C R).CoversRequired k i t ↔
      Possible k i t ∧ ∃ r, distance (C.mask i r)
        (nearest (C.mask i r) t.dag t.log i k (i.val+1)) ≤ R := by
  rw [covers_iff]
  constructor
  · rintro ⟨T, active, ⟨r, small⟩, req, time⟩
    exact ⟨least_timed req active time, r, (optimal active req time).trans small⟩
  · rintro ⟨ok, r, small⟩
    exact ⟨_, nearest_active, ⟨r, small⟩, nearest_required (closed r), nearest_timed ok⟩

def through (m q : Nat) : Menu m q 1 where
  mask a _ := ⟨fun _ ↦ true, fun j ↦ decide (j ≤ a)⟩
  active _ _ := by simp
  fallback := 0

theorem prefix_closed (r : Fin 1) :
    ((through m q).mask i r).Required t.dag t.log := by
  intro j mark
  exact ⟨fun _ _ ↦ rfl, fun _ dep ↦ decide_eq_true (dep.lt.le.trans (of_decide_eq_true mark))⟩

def exceptions : Finset (Coord m q) :=
  Finset.univ.filter (fun a ↦ value ((through m q).mask i 0) a = true ∧
    value (largest t.dag t.log q k (i.val+1)) a = false)

theorem prefix_distance (valid : Possible k i t) (r : Fin 1) :
    distance ((through m q).mask i r)
      (nearest ((through m q).mask i r) t.dag t.log i k (i.val+1)) =
      (exceptions k i t).card := by
  have sub : Sub (least t.dag t.log i) ((through m q).mask i r) :=
    least_subset (prefix_closed i t r) ((through m q).active i r)
  unfold distance
  congr 1
  ext a
  simp only [mem_delta, nearest_value, exceptions, Finset.mem_filter, Finset.mem_univ, true_and]
  have h := sub.atCoord a
  change _ ↔ value ((through m q).mask i r) a = true ∧ _
  cases v : value ((through m q).mask i r) a with
  | false =>
    have no : value (least t.dag t.log i) a = false :=
      Bool.eq_false_iff.mpr fun x ↦ (by decide : true ≠ false) ((h x).symm.trans v)
    simp [no]
  | true =>
    have top := (sub_largest (least_required _ _ _) valid).atCoord a
    cases h₁ : value (least t.dag t.log i) a with
    | true => simp [top h₁]
    | false => simp

theorem covers_prefix :
    (expand (through m q) R).CoversRequired k i t ↔
      Possible k i t ∧ (exceptions k i t).card ≤ R := by
  rw [covers_nearest _ R k i t (prefix_closed i t)]
  refine and_congr_right fun ok ↦ ?_
  simp only [prefix_distance k i t ok, exists_const]

end Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood

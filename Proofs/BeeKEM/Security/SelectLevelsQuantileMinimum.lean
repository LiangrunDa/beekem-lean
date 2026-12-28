module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileIff

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {B : Nat} {w : Weight}

def entry (l : Nat) := if 0 < l then 2 * l else 1

def charge (M : Profile m q) (T : Finset (Coord m q)) :=
  ∏ a ∈ T, entry (level M a)

theorem entry_pos (l : Nat) : 0 < entry l := by unfold entry; split <;> omega

theorem entry_mono {l u : Nat} (le : l ≤ u) : entry l ≤ entry u := by
  unfold entry
  split_ifs <;> omega

theorem charge_eq (M : Profile m q) (T : Finset (Coord m q)) :
    charge M T = 2^(support M T).card * Lineage.volume T.toRight M := by
  have eq (a : Coord m q) : entry (level M a) =
      (if 0 < level M a then 2 else 1) * max 1 (level M a) := by
    unfold entry
    split <;> omega
  simp only [charge,eq,prod_mul_distrib,volume_prod,← prod_filter,prod_const,support]

theorem charge_le_bill : charge M T ≤ bill c M N T := by
  rw [charge_eq,bill]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left ..) _)

theorem charge_mono {J : Finset (Coord m q)} (le : Contains N M) (sub : J ⊆ T) :
    charge M J ≤ charge N T := by
  refine (prod_le_prod (s := J) (f := fun a ↦ entry (level M a))
    (g := fun a ↦ entry (level N a)) (fun a _ ↦ entry_mono (Retention.level_le le a))).trans ?_
  exact prod_le_prod_of_subset_of_one_le sub fun a _ _ ↦ entry_pos _

theorem charge_edits (hh : 0 < h) {J : Finset (Coord m q)} (small : (J \ T).card ≤ R)
    (bounded : ∀ j, M.keep j ≤ h) :
    charge M J ≤ (2*h)^R * charge M T := by
  have cap (a : Coord m q) : entry (level M a) ≤ 2*h := by
    refine (entry_mono (u := h) ?_).trans (by simp [entry,hh])
    cases a with
    | inl x => exact (LeafChoice.bit_bound (M.initial x)).trans hh
    | inr j => exact bounded j
  have left : charge M (J \ T) ≤ (2*h)^R := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by positivity : 0 < 2*h) small)
    rw [← prod_const]
    exact prod_le_prod fun a _ ↦ cap a
  have eq : charge M J = charge M (J \ T) * charge M (J ∩ T) := by
    unfold charge
    have dis : Disjoint (J \ T) (J ∩ T) := disjoint_of_subset_right inter_subset_right sdiff_disjoint
    rw [← prod_union dis,sdiff_union_inter]
  rw [eq]
  exact Nat.mul_le_mul left (charge_mono (RowBox.reflexive M) inter_subset_right)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

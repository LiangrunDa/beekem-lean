module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalTable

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

open Strata (flat)

def peak (M : Profile m q) (T : Finset (Coord m q)) :=
  T.toRight.sup M.keep

theorem flat_bounds {l : Fin (h+1)} :
    bounds (flat m q l) M T ↔ peak M T ≤ l.val := by
  rw [peak,Finset.sup_le_iff]
  constructor
  · intro all j mem
    exact all (.inr j) (mem_toRight.mp mem)
  intro all a mem
  cases a with
  | inl x => exact LeafChoice.bit_bound _
  | inr j => exact all j (mem_toRight.mpr mem)

theorem peak_le (le : ∀ j, M.keep j ≤ h) : peak M T ≤ h :=
  Finset.sup_le fun j _ ↦ le j

def cap (h : Nat) (M : Profile m q) (T : Finset (Coord m q)) : Fin (h+1) :=
  ⟨min (peak M T) h,Nat.lt_succ_of_le (min_le_right ..)⟩

theorem cap_bounds (le : ∀ j, M.keep j ≤ h) : bounds (flat m q (cap h M T)) M T :=
  flat_bounds.mpr (le_min le_rfl (peak_le le))

theorem bill_mono {c' : Seed m q h} (le : Contains N V) (sub : ∀ a ∈ T, want c a ≤ want c' a) :
    bill c M N T ≤ bill c' M V T := by
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right (pressure_mono le sub (Subset.refl _)) (by positivity)

theorem cap_best {l : Fin (h+1)} (ok : bounds (flat m q l) M T) :
    bill (flat m q (cap h M T)) M N T ≤ bill (flat m q l) M N T := by
  refine bill_mono (RowBox.reflexive _) ?_
  rintro (x|j) _
  · exact le_rfl
  exact (min_le_left _ _).trans (flat_bounds.mp ok)

theorem flat_iff (le : ∀ j, M.keep j ≤ h) :
    (∃ l : Fin (h+1), bounds (flat m q l) M T ∧ bill (flat m q l) M N T ≤ B) ↔
      bill (flat m q (cap h M T)) M N T ≤ B := by
  constructor
  · rintro ⟨l,ok,cheap⟩
    exact (cap_best ok).trans cheap
  exact fun cheap ↦ ⟨_,cap_bounds le,cheap⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

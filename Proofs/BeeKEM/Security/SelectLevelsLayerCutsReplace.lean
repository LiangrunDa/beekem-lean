module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (level want Good)
open RowBox (roof)
open Cover (touched)
open TracePlan (required)
open Names (mandatory)
open LeafChoice (blocked)

variable {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}
    {k L B R : Nat} {E : Evidence m q h} {M N : Profile m q}
    {T : Finset (Slot q)} {f : Slot q → Nat} {v : Stack q h} {d : Fin h}
    {A : Finset (User m)}

variable {α : Type} [Fintype α] [Nonempty α] {F : α → Seed m q h}

theorem base_fit (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (old : TracePlan.CheckedOld hh k i t) (low : charge hh k i t ≤ B)
    (few : excess hh i t ≤ R) : fits h k (B*(q+1)^R) i t :=
  dual_fit hh (Retention.mandatory hh ((run.checked hit).mpr old)) low few

theorem symmetric_fit (sym : invariant F) (run : Replay.RealLog q hh k t)
    (yes : Density.Dense F B k 0 i t) (few : excess hh i t ≤ R) :
    fits h k (B*(q+1)^R) i t := by
  have le : Fintype.card α ≤ B * (sampleSet F k i t).card := yes
  obtain ⟨a,mem⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le le))
  have ok := (accepted_iff run).mp mem
  have good := Retention.mandatory hh (TracePlan.full_of_valid ok (Replay.Mixed.deep i (F a)).ge)
  exact dual_fit hh good (dense_le sym run yes) few

theorem replace_symmetric (sym : invariant F) (run : Replay.RealLog q hh k t)
    (yes : Density.Dense F B k 0 i t) (few : excess hh i t ≤ R) :
    Density.Dense (seed (h := h)) (rate h (B*(q+1)^R)) k 0 i t :=
  dense (symmetric_fit sym run yes few)

theorem fits_charge (run : Replay.RealLog q hh k t) (ok : fits h k B i t) :
    charge hh k i t ≤ rate h B :=
  dense_le (invariant_seed m q h) run (dense ok)

def sides (E : Evidence m q h) (T : Finset (Slot q)) (M : Profile m q) (f : Slot q → Nat) :=
  min (must M).card (avoid E).card + ∑ d : Fin h,
    min (lowerRows T f d).card (upperRows T (roof E M) d).card

theorem cost_sides (good : Good E i M) (valid : inside M (roof E M) T f) :
    cost E T M f ≤ (m+q+2)^(sides E T M f) := by
  rw [cost,price,sides,pow_add,← prod_pow_eq_pow_sum]
  apply Nat.mul_le_mul
  · exact (SplitRows.separate_pow (apart good)).trans (Nat.pow_le_pow_left (by omega) _)
  exact prod_le_prod fun d _ ↦ (SplitRows.separate_pow (disjoint valid d)).trans
    (Nat.pow_le_pow_left (by omega) _)

theorem side_fit (good : Good (Evidence.byLog q h k t) i M)
    (valid : inside M (roof (Evidence.byLog q h k t) M) (rows i t) f)
    (le : sides (Evidence.byLog q h k t) (rows i t) M f ≤ R) :
    fits h k ((m+q+2)^R) i t := by
  exact ⟨_,_,good,valid,(cost_sides good valid).trans (Nat.pow_le_pow_right (by omega) le)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

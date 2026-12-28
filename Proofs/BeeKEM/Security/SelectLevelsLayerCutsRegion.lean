module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsRows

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

abbrev Space (m q h : Nat) := Sample m × Stack q h

def seed (u : Space m q h) : Seed m q h :=
  (Names.mask (pick u.1),fun j ↦ ⟨highest u.2 j,Nat.lt_succ_of_le (highest_le _ _)⟩)

def must (M : Profile m q) := univ.filter fun b ↦ M.initial b = true

def avoid (E : Evidence m q h) := univ.filter fun b ↦ E.initial b = false

def rows (i : Slot q) (t : Transcript (User m)) := (touched i t.log).toRight

def cost (E : Evidence m q h) (T : Finset (Slot q)) (M : Profile m q) (f : Slot q → Nat) :=
  Separator.fee (must M) (avoid E) *
    price (lowerRows T f : Layers q h) (upperRows T (roof E M))

def region (E : Evidence m q h) (T : Finset (Slot q)) (M : Profile m q) (f : Slot q → Nat) :=
  hits (must M) (avoid E) ×ˢ draws h T f (roof E M)

variable {b : User m} {u : Space m q h}

theorem mem_must : b ∈ must M ↔ M.initial b = true := by simp [must]
theorem mem_avoid : b ∈ avoid E ↔ E.initial b = false := by simp [avoid]

theorem apart (good : Good E i M) : Disjoint (must M) (avoid E) :=
  disjoint_left.mpr fun b ha hb ↦ Bool.noConfusion
    ((good.1.1 b (mem_must.mp ha)).symm.trans (mem_avoid.mp hb))

theorem range_iff :
    u.1 ∈ hits (must M) (avoid E) ↔ SplitRows.InRange E M (pick u.1) := by
  simp only [mem_hits,SplitRows.InRange,Names.mask,decide_eq_true_eq,subset_iff,
    mem_must,disjoint_left,mem_avoid,Bool.not_eq_false]

theorem region_lower (good : Good E i M) (valid : inside M (roof E M) T f) :
    Fintype.card (Space m q h) ≤ 6^(h+1) * cost E T M f ^ 2 * (region E T M f).card := by
  have a := lower (apart good)
  have b := stack_lower (h := h) (disjoint valid)
  rw [Fintype.card_prod]
  refine (Nat.mul_le_mul a b).trans_eq ?_
  rw [cost,region,card_product,draws,mul_pow,pow_succ 6 h]
  ac_rfl

theorem region_upper (good : Good E i M) (valid : inside M (roof E M) T f) :
    cost E T M f * (region E T M f).card ≤ Fintype.card (Space m q h) := by
  rw [cost,region,card_product,draws,Fintype.card_prod,mul_mul_mul_comm]
  exact Nat.mul_le_mul (upper (apart good)) (stack_upper (disjoint valid))

theorem serves (good : Good (Evidence.byLog q h k t) i M)
    (valid : inside M (roof (Evidence.byLog q h k t) M) (rows i t) f)
    (mem : u ∈ region (Evidence.byLog q h k t) (rows i t) M f) :
    Density.Serves k 0 i (seed u) t := by
  obtain ⟨left,right⟩ := mem_product.mp mem
  have yes := produces valid (fun j _ ↦ ((Evidence.byLog q h k t).limit_ok j M).1) right
  refine RowBox.close_iff.mpr ⟨M,good,?_⟩
  rw [Nat.le_zero,card_eq_zero]
  apply eq_empty_of_forall_notMem
  rintro (b|j) bad
  · have fit := SplitRows.left_range (range_iff.mp left) (seed u) b
    exact (mem_filter.mp bad).2.elim fit.1.not_gt fit.2.not_gt
  obtain ⟨seen,out⟩ := mem_filter.mp bad
  have fit := yes j (mem_toRight.mpr seen)
  exact out.elim fit.1.not_gt fit.2.not_gt

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

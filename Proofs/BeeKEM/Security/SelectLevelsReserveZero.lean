module

public import Proofs.BeeKEM.Security.SelectLevelsReserveTable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Finset
open Participation (authors mem_authors)

def zero (m q : Nat) : Options m q := fun _ ↦ {0}

variable {i : Slot q} {t : Transcript (User m)}

theorem outside_zero (x : User m) :
    x ∈ outside (zero m q) (plan i t) ↔ 0 < tip t.dag t.log (i.val+1) x := by
  rw [outside_iff,zero,mem_singleton,← Fin.val_inj]
  exact Nat.pos_iff_ne_zero.symm

theorem zero_sub (i : Slot q) (t : Transcript (User m)) :
    outside (zero m q) (plan i t) ⊆ authors i t := by
  intro x hx
  have pos := (outside_zero _).mp hx
  exact mem_authors.mpr ⟨_,tip_mem pos⟩

theorem zero_exact (log : Timing.Actual t.dag t.log) (up : IsUpdate t.log (i.val+1)) :
    outside (zero m q) (plan i t) = authors i t := by
  refine Subset.antisymm (zero_sub i t) ?_
  intro x hx
  obtain ⟨e,mem,yes⟩ := mem_authors.mp hx
  have pos : 0 < e := by
    rcases mem_insert.mp mem with eq|h
    · rw [eq]; exact Nat.zero_lt_succ _
    exact log.past _ (Nat.zero_lt_succ _) up _ h
  exact (outside_zero _).mpr (pos.trans_le (le_tip mem yes))

theorem positive_ids (log : Timing.Actual t.dag t.log) :
    (outside (zero m q) (plan i t)).card ≤ i.val+1 := by
  let f := tip t.dag t.log (i.val+1)
  have good (x) (hx : x ∈ outside (zero m q) (plan i t)) : 0 < f x :=
    (outside_zero _).mp hx
  have cap : (outside (zero m q) (plan i t)).card ≤ (Icc 1 (i.val+1)).card := by
    apply card_le_card_of_injOn f
    · exact fun x hx ↦ mem_Icc.mpr ⟨good x hx,tip_le⟩
    intro x hx y hy eq
    apply log.unique _ (good x hx) _ _ (tip_mem (good x hx)).2
    rw [eq]
    exact (tip_mem (good y hy)).2
  simpa using cap

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

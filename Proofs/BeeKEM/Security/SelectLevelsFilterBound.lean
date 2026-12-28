module

public import Proofs.BeeKEM.Security.SelectLevelsFilterScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Finset
open Reserve (Covers Protects Policy skip tip)

variable {i j : Slot q} {t : Transcript (User m)} {M : Mask q}

open Participation (authors)

theorem count_pos {L : Nat} (q : Nat) (pos : 0 < L) : 0 < count q L := by
  obtain ⟨D,mem,_⟩ := Separator.all q L ∅ ∅ (disjoint_empty_left _) (by simp [Separator.fee]; exact pos)
  exact card_pos.mpr ⟨D,mem⟩

theorem bar_card (log : Timing.Actual t.dag t.log) (up : IsUpdate t.log (i.val+1)) :
    (bar i t).card = (authors i t).card := by
  let f := tip t.dag t.log (i.val+1)
  let g := fun x ↦ Target.slot q (f x-1)
  have pos (x) : x ∈ authors i t ↔ 0 < f x := by
    rw [← Reserve.zero_exact log up]
    exact Reserve.outside_zero x
  have exactId (x) (mem : x ∈ authors i t) : (g x).val+1 = f x :=
    (slot (i := i) ((pos x).mp mem) Reserve.tip_le).1
  have eq : bar i t = (authors i t).image g := by
    ext j
    rw [mem_bar,mem_image]
    constructor
    · rintro ⟨x,hit⟩
      have mem := (pos x).mpr ((Nat.zero_lt_succ _).trans_eq hit.symm)
      exact ⟨x,mem,Fin.ext (Nat.succ.inj ((exactId _ mem).trans hit))⟩
    rintro ⟨x,mem,rfl⟩
    exact ⟨x,(exactId _ mem).symm⟩
  rw [eq]
  apply card_image_of_injOn
  intro x hx y hy hit
  have same : f x = f y := by rw [← exactId _ hx,← exactId _ hy,hit]
  have first := Reserve.tip_mem ((pos _).mp hx)
  have last := Reserve.tip_mem ((pos _).mp hy)
  apply log.unique _ ((pos _).mp hx) _ _ first.2
  rw [same]
  exact last.2

theorem price_pow (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    {r : Nat} (few : min (authors i t).card (need k i t).card ≤ r) :
    price k i t ≤ (q+1)^r := by
  rw [← bar_card log hit.2.2] at few
  exact (SplitRows.separate_pow (separate log hit)).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) few)

theorem price_two :
    price k i t ≤ 2^((bar i t).card + (need k i t).card) := by
  let X := range ((bar i t).card + (need k i t).card)
  have sub : X.powersetCard (bar i t).card ⊆ X.powerset := fun _ h ↦
    mem_powerset.mpr (mem_powersetCard.mp h).1
  have le := card_le_card sub
  simpa only [price,Separator.fee,card_powersetCard,card_powerset,X,card_range] using le

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook

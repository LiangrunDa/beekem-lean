module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixBillResult

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (Chart)
open Turns (demand mem_demand want bans mem_bans atSlot segment)
open TracePlan (required)
open Timing (counter)

variable {m q h k R r l : Nat} {hh : 0 < h} {i j : Slot q}
    {t : Transcript (User m)} {s : View} {b : User m} {M : Mask m q}
    {C : Word m q R}

open Neighborhood (Sub)
open Online

variable {A : Finset (User m)} {L : Nat}

def front (i : Slot q) (A : Finset (User m)) : Mask m q :=
  ⟨fun b ↦ decide (b ∈ A),fun j ↦ decide (j ≤ i)⟩

theorem front_mask : front i A = Cuts.mask i A univ := by
  have rule : (fun j : Slot q ↦ decide (j ≤ i)) =
      fun j ↦ decide (j = i ∨ j < i ∧ j ∈ (univ : Finset (Slot q))) := by
    funext j
    simp [le_iff_eq_or_lt]
  exact congrArg (fun rows ↦ Mask.mk (fun b ↦ decide (b ∈ A)) rows) rule

theorem rows_le (le : i ≤ j) : Sub (front i (∅ : Finset (User m))) (front j A) :=
  ⟨fun b on ↦ (notMem_empty b (of_decide_eq_true on)).elim,
    fun _ yes ↦ decide_eq_true ((of_decide_eq_true yes).trans le)⟩

theorem front_le : Sub (front i A) (through m i) :=
  ⟨fun _ _ ↦ rfl,fun _ ↦ id⟩

def rowBill (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  price (front i ∅) hh k i t

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem front_bill (safe : Disjoint A (LeafChoice.blocked k t)) :
    price (front i A) hh k i t = rowBill hh k i t := by
  have clear : (Cuts.mask i A ∅).OutsideWallet t.log k :=
    Cuts.free_iff.mpr ⟨safe,Cuts.target_permitted run hit,disjoint_empty_left _⟩
  have eq : blocked (front i A) k t = blocked (front i ∅) k t := by
    funext b
    apply Subset.antisymm
    · intro r mem
      obtain ⟨ban,sel⟩ := mem_inter.mp mem
      rcases mem_demand.mp sel with ⟨init,rfl⟩|⟨j,take,up,rfl⟩
      · exact (disjoint_left.mp ((Turns.outside_iff run.log).mp clear b)
          (mem_demand.mpr (.inl ⟨init,rfl⟩)) ban).elim
      exact mem_inter.mpr ⟨ban,mem_demand.mpr (.inr ⟨j,take,up,rfl⟩)⟩
    exact inter_subset_inter_left (demand_mono (rows_le le_rfl))
  rw [price,eq]
  rfl

theorem split_iff (first : Cuts.firstCost hh k i t ≤ L) (R : Nat) :
    (∃ j : Slot q, ∃ a, ∃ C : Word m q R,
      Covers (result (front j (FilterBook.book m L a)) C t) hh k i t) ↔
      Cuts.Full hh k i t ∧ rowBill hh k i t ≤ R := by
  constructor
  · rintro ⟨j,a,ok⟩
    obtain ⟨sub,full,low⟩ := (exact_price run hit R).mp ok
    have le : i ≤ j := of_decide_eq_true (target_row sub)
    exact ⟨full,(price_mono run hit full (rows_le le)).trans low⟩
  rintro ⟨full,low⟩
  obtain ⟨a,sub,safe⟩ := Cuts.separates full.initial_clear first
  refine ⟨i,a,(exact_price run hit R).mpr ⟨?_,full,?_⟩⟩
  · rw [front_mask,Cuts.contains_iff run hit.2.2]
    exact ⟨sub,subset_univ _⟩
  rwa [front_bill run hit safe]

theorem rowBill_le (full : Cuts.Full hh k i t) :
    rowBill hh k i t ≤ price (through m i) hh k i t :=
  price_mono run hit full front_le

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction

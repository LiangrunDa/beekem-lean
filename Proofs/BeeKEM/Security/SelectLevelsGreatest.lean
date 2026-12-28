module

public import Proofs.BeeKEM.Security.SelectLevelsCuts
public import Proofs.BeeKEM.Security.NeighborhoodFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Wallet

open Neighborhood (Coord value distance delta mem_delta inter)
variable {M N : Mask m q} {k : Nat} {i j : Slot q} {t : Transcript (User m)}

def singleton (q : Nat) (x : User m) : Mask m q :=
  ⟨fun b ↦ decide (b = x),fun _ ↦ false⟩

def greatest (q k : Nat) (t : Transcript (User m)) : Mask m q :=
  ⟨fun b ↦ Scan.outsideWallet (singleton q b) t.log k,
    fun j ↦ Scan.walletClear t.dag t.log k j⟩

theorem greatest_row :
    (greatest q k t).row j = true ↔ (rosterLeast t.dag t.log j).OutsideWallet t.log k :=
  Scan.outsideWallet_iff

theorem greatest_initial {x : User m} :
    (greatest q k t).initial x = true ↔ ∀ s, Query.compromise x s ∈ t.log →
      k ≤ Scan.later t.log s x (Scan.lastAdd t.log s x) := by
  rw [greatest, Scan.outsideWallet_iff]
  constructor
  · exact fun ok s leak ↦ (ok x s leak).1 (decide_eq_true rfl)
  intro ok b s leak
  refine ⟨fun mark ↦ ?_,fun _ no ↦ (Bool.false_ne_true no).elim⟩
  have eq : b = x := of_decide_eq_true mark
  subst b
  exact ok s leak

theorem sub_greatest (on : M.Rostered t.dag t.log) (free : M.OutsideWallet t.log k) :
    Neighborhood.Sub M (greatest q k t) :=
  ⟨fun _ mark ↦ greatest_initial.mpr fun _ leak ↦ (free _ _ leak).1 mark,
   fun _ mark ↦ greatest_row.mpr (rosterLeast_wallet on mark free)⟩

theorem greatest_rostered (q k : Nat) (t : Transcript (User m)) :
    (greatest q k t).Rostered t.dag t.log := by
  intro a mark
  have sub := sub_greatest (rosterLeast_rostered t.dag t.log a) (greatest_row.mp mark)
  obtain ⟨ini,row⟩ := rosterLeast_rostered t.dag t.log a a (rosterLeast_active ..)
  exact ⟨fun b need ↦ sub.1 b (ini b need),fun j dep ↦ sub.2 j (row j dep)⟩

theorem greatest_free (q k : Nat) (t : Transcript (User m)) :
    (greatest q k t).OutsideWallet t.log k :=
  fun b s leak ↦ ⟨fun mark ↦ greatest_initial.mp mark s leak,fun j mark ↦
    ((greatest_row.mp mark) b s leak).2 j (rosterLeast_active ..)⟩

theorem greatest_iff (on : M.Rostered t.dag t.log) :
    M.OutsideWallet t.log k ↔ Neighborhood.Sub M (greatest q k t) :=
  ⟨sub_greatest on,fun sub ↦ (greatest_free q k t).down sub.1 sub.2⟩

theorem union_rostered (on : M.Rostered t.dag t.log) (more : N.Rostered t.dag t.log) :
    (Neighborhood.merge M N).Rostered t.dag t.log := by
  intro j active
  rcases Bool.or_eq_true_iff.mp active with a|b
  · exact ⟨fun x h ↦ Bool.or_eq_true_iff.mpr (.inl ((on j a).1 x h)),
      fun u h ↦ Bool.or_eq_true_iff.mpr (.inl ((on j a).2 u h))⟩
  exact ⟨fun x h ↦ Bool.or_eq_true_iff.mpr (.inr ((more j b).1 x h)),
    fun u h ↦ Bool.or_eq_true_iff.mpr (.inr ((more j b).2 u h))⟩

theorem inter_rostered (on : M.Rostered t.dag t.log) (more : N.Rostered t.dag t.log) :
    (inter M N).Rostered t.dag t.log := by
  intro j active
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp active
  exact ⟨fun x h ↦ Bool.and_eq_true_iff.mpr ⟨(on j a).1 x h,(more j b).1 x h⟩,
    fun u h ↦ Bool.and_eq_true_iff.mpr ⟨(on j a).2 u h,(more j b).2 u h⟩⟩

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

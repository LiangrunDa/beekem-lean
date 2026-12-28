module

public import Proofs.BeeKEM.Security.SelectLevelsWalletAll
public import Proofs.BeeKEM.Security.CoverFamily
public import Proofs.BeeKEM.Security.PinsPositions

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Wallet

open Neighborhood (Coord value)
open Lottery.Pins (positions enough subset)

variable {L d k : Nat} {C : Menu m q L} {i : Slot q} {t : Transcript (User m)}

def Blocked (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∃ x s, Query.compromise x s ∈ t.log ∧
    ((RosterNeeds t.dag t.log i x ∧ Scan.later t.log s x (Scan.lastAdd t.log s x) < k) ∨
      ∃ j, RosterDepends t.dag t.log i j ∧ j.val+1 ∈ s ∧ Query.update x (j.val+1) ∈ t.log ∧
        Scan.issuedAfter t.log s x (j.val+1) < k)

theorem blocked_iff :
    Blocked k i t ↔ ¬ (rosterLeast t.dag t.log i).OutsideWallet t.log k := by
  simp only [Blocked,Mask.OutsideWallet,rosterLeast_row,rosterLeast_initial,not_forall,not_and_or,
    exists_prop,not_le]

theorem Cleared.free (ok : Cleared C k i t) :
    (rosterLeast t.dag t.log i).OutsideWallet t.log k := by
  rcases ok with found | all
  · exact Scan.outsideWallet_iff.mp (C.clear_of_wallet found)
  exact all.down (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem rejected_of_blocked (C : Menu m q L) (hit : Screen.Accept k i.val t)
    (bad : Blocked k i t) : rejected C k i t :=
  ⟨hit,fun ok ↦ blocked_iff.mp bad ok.free⟩

variable {T : CoveringArray.Table (Coord m q) L} (pos : 0 < L)

theorem array_cleared (cover : CoveringArray.Covers d T)
    (free : (rosterLeast t.dag t.log i).OutsideWallet t.log k)
    (small : (positions k i t).card ≤ d) :
    Cleared (Cover.menu T pos) k i t := by
  obtain ⟨r,agree⟩ := cover _ small (value (rosterLeast t.dag t.log i))
  exact .inl ⟨r,enough free _ agree⟩

theorem array_rejected (cover : CoveringArray.Covers d T)
    (few : Screen.Accept k i.val t → ¬ Blocked k i t → (positions k i t).card ≤ d) :
    rejected (Cover.menu T pos) k i t ↔ Screen.Accept k i.val t ∧ Blocked k i t := by
  constructor
  · rintro ⟨hit,no⟩
    refine ⟨hit,by_contra fun ok ↦ no (array_cleared pos cover ?_ (few hit ok))⟩
    exact not_not.mp (mt blocked_iff.mpr ok)
  exact fun ⟨hit,bad⟩ ↦ rejected_of_blocked _ hit bad

theorem positions_bound (len : t.log.length ≤ q+1) (hit : Screen.Accept k i.val t)
    (free : ¬ Blocked k i t) : (positions k i t).card ≤ q-1 := by
  obtain ⟨u,c,ask⟩ := hit.2.1
  obtain ⟨v,up⟩ := hit.2.2
  have le := Cover.count_marked i t.log u v c ask up
  have sub := subset (not_not.mp (mt blocked_iff.mpr free))
  exact (Finset.card_le_card sub).trans (by omega)

theorem budget_rejected (cover : CoveringArray.Covers (q-1) T) (len : t.log.length ≤ q+1) :
    rejected (Cover.menu T pos) k i t ↔ Screen.Accept k i.val t ∧ Blocked k i t :=
  array_rejected pos cover (positions_bound len)

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

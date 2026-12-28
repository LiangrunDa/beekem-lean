module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderAll
public import Proofs.BeeKEM.Security.SelectLevelsAncestorCheckAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Instant

open Agreement
open Phase.Private.Single

open Finset
open AncestorCheck (age linked clash Report Cause Token Missing)
open TracePlan (required stale recent extra)
open Timing (EntryLog)

variable {p : Rule (User m)} {t : Transcript (User m)} {s : View} {x : User m}
    {hh : 0 < h} {i j : Slot q} {e : Nat} {a : Token m q}

def Separate (t : Transcript (User m)) : Prop :=
  ∀ x y e, 0 < e → Query.update x e ∈ t.log → Query.add y x e ∉ t.log

theorem separate_of_aligned {v : BeeKEM.Sample (User m) P}
    (aligned : Roster.Aligned v t.dag t.log) : Separate t := by
  intro x y e pos rot invite
  have records := aligned.records e pos
  cases ((records _).mp (Roster.update_log.mpr rot)).2.symm.trans
    ((records _).mp (Roster.add_log.mpr invite)).2

theorem add_earlier (sep : Separate t) (pos : 0 < e) (up : Query.update x e ∈ t.log) :
    Scan.lastAdd t.log (t.dag.atEvent e) x < e := by
  by_cases yes : 0 < Scan.lastAdd t.log (t.dag.atEvent e) x
  · obtain ⟨seen,y,invite⟩ := Exposure.last_event (t := t) yes
    exact t.dag.ranked ((mem_insert.mp seen).resolve_left
      fun eq ↦ sep x y e pos up (eq ▸ invite))
  omega

theorem Ledger.empty (ledger : Ledger p (Reserve.ids m) t) (sep : Separate t)
    (leak : Query.compromise x s ∈ t.log) (zero : age t x s (q := q) none < 1) : s = ∅ := by
  rcases ledger.only x s leak with empty|⟨e,pos,_,rot,rfl⟩
  · exact empty
  exact (zero.not_ge (card_pos.mpr
    ⟨e,mem_filter.mpr ⟨mem_insert_self ..,add_earlier sep pos rot,Scan.mem_updates.mpr rot⟩⟩)).elim

theorem Ledger.just_read {M : Profile m q} (ledger : Ledger p (Reserve.ids m) t)
    (leak : Query.compromise x s ∈ t.log) (bad : clash M t 1 x s (some j)) :
    s = t.dag.atEvent (j.val+1) ∧ p x (j.val+1) = false := by
  obtain ⟨⟨_,seen,_⟩,less⟩ := bad
  rcases ledger.only x s leak with rfl|⟨e,_,read,up,rfl⟩
  · exact (notMem_empty _ seen).elim
  rcases mem_insert.mp seen with eq|prior
  · exact eq.symm ▸ (show t.dag.atEvent e = t.dag.atEvent e ∧ p x e = false from ⟨rfl,read⟩)
  exact (less.not_ge (card_pos.mpr ⟨e,mem_filter.mpr
    ⟨Scan.mem_personalEvents.mpr ⟨mem_insert_self ..,.inr up⟩,t.dag.ranked prior⟩⟩)).elim

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

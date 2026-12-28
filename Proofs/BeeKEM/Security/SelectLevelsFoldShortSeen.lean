module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShortReturn

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

theorem sample (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1)) :
    ∃ (P : Suite) (v : BeeKEM.Sample (User m) P), Roster.Aligned v t.dag t.log ∧
      Authored v.net v.ops v.seen ∧ v.seen.card + t.log.countP readOnly ≤ q := by
  cases run with
  | mk K e f x y w B limit _ _ =>
    let D := generate m q h hh K e
    let v := D.derivedFinal f B k w (x,y)
    let r := ((D.derived f).game.run B k w (x,y)).log.countP readOnly
    have log := Roster.aligned_derived D k (x,y) w B f
    refine ⟨_,v,log,ProximityLog.derived D k (x,y) w B f,?_⟩
    have sub : v.seen ⊆ Icc 1 (q-r) := by
      intro j hj
      have total : j+1+r ≤ q+1 := derived D k (x,y) w B f limit hj
      exact mem_Icc.mpr ⟨log.positive _ hj,by omega⟩
    have card := card_le_card sub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at card
    change v.seen.card + r ≤ q
    obtain ⟨hj,_⟩ := Lineage.update hh K e f k x y w B i up
    have total : i.val+1+1+r ≤ q+1 := derived D k (x,y) w B f limit hj
    omega

theorem independent_updates (log : Roster.Aligned v t.dag t.log)
    (up : Query.update b j ∈ t.log) (pos : 0 < j)
    (other : Query.update a d ∈ t.log) (early : 0 < d) (ne : d ≠ j) :
    (changes v v.seen).card+2 ≤ v.seen.card := by
  have fresh {x : User m} {r : Nat} (msg : Query.update x r ∈ t.log) (hp : 0 < r) :
      r ∈ v.seen ∧ r ∉ changes v v.seen := by
    obtain ⟨hr,τ,sent⟩ := update_of_log log hp msg
    refine ⟨hr,fun on ↦ ?_⟩
    have bad : v.net.isUpdate r = false := (mem_filter.mp on).2
    simp [Network.isUpdate,(v.honest r hr).2,sent,Action.send] at bad
  obtain ⟨hj,outj⟩ := fresh up pos
  obtain ⟨hd,outd⟩ := fresh other early
  have sub := insert_subset hd (insert_subset hj
    (show changes v v.seen ⊆ v.seen from filter_subset _ _))
  have size := card_le_card sub
  rw [card_insert_of_notMem (by simp [ne,outd]),card_insert_of_notMem outj] at size
  exact size

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSmallResult

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

theorem no_join {u : User m} (sent : Roster.eventAt t.log j = some (.update u)) :
    joins t j = none := by rw [joins,sent]

theorem leave_no_join (del : leaves t j = some b) : joins t j = none := by
  unfold leaves at del
  split at del
  · rename_i _ _ eq
    rw [joins,eq]
  contradiction

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem past_le : (t.dag.past (i.val+1)).card ≤ i.val := by
  let p := t.dag.past (i.val+1)
  have small : p ⊆ Icc 1 i.val := by
    intro j hj
    exact mem_Icc.mpr ⟨(run.log.toActual.event (Nat.succ_pos _) up).pos _
      (mem_insert_of_mem hj),Nat.le_of_lt_succ (t.dag.ranked hj)⟩
  have bound := card_le_card small
  rw [Nat.card_Icc,Nat.add_sub_cancel] at bound
  exact bound

theorem past_population (free : s ⊆ t.dag.past (i.val+1)) (skip : ∀ j ∈ s, joins t j = none) :
    (people i t).card + s.card ≤ (t.dag.past (i.val+1)).card+1 := by
  let p := t.dag.past (i.val+1)
  obtain ⟨_,sent⟩ := (Cone.is_update run up (mem_insert_self ..)).mp up
  have sub : (people i t).image some ⊆
      insert (Roster.creator t.dag t.log (i.val+1)) ((p \ s).image (joins t)) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    rcases (mem_filter.mp hx).2 with eq|add
    · exact mem_insert.mpr (.inl eq.symm)
    obtain ⟨j,hj,atj⟩ := mem_image.mp add
    rcases mem_insert.mp hj with rfl|old
    · rw [no_join sent] at atj
      contradiction
    exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_sdiff.mpr ⟨old,fun yes ↦
      by rw [skip j yes] at atj; contradiction⟩,atj⟩)
  have size := (card_le_card sub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right card_image_le 1))
  rw [card_image_of_injective _ (fun _ _ ↦ Option.some.inj)] at size
  have sum : (p \ s).card + s.card = p.card := card_sdiff_add_card_eq_card free
  change _ ≤ p.card+1
  omega

theorem population (free : s ⊆ t.dag.past (i.val+1)) (skip : ∀ j ∈ s, joins t j = none) :
    (people i t).card + s.card ≤ i.val+1 :=
  (past_population run up free skip).trans (Nat.add_le_add_right (past_le run up) 1)

theorem people_bound : (people i t).card ≤ i.val+1 := by
  simpa using population run up (empty_subset _) (by simp)

omit up in
theorem requests (hit : Screen.Accept k i.val t) :
    i.val + 2 + t.log.countP readOnly ≤ q+1 := by
  cases run with
  | mk K e f x y w B limit _ _ =>
    obtain ⟨mem,_⟩ := Lineage.update hh K e f k x y w B i hit.2.2
    exact derived _ k (x,y) w _ f limit mem

omit up in
theorem with_snapshot (hit : Screen.Accept k i.val t) (leak : Query.compromise b s ∈ t.log) :
    i.val+3 ≤ q := by
  obtain ⟨_,_,ask⟩ := hit.2.1
  have low := two ask leak
  have high := requests run hit
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

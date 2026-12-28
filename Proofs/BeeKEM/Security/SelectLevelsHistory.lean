module

public import Proofs.BeeKEM.Security.SelectLevelsCharges

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Wallet

open Neighborhood (Coord value distance delta mem_delta inter)
variable {M N : Mask m q} {k : Nat} {i j : Slot q} {t : Transcript (User m)}

variable {v : BeeKEM.Sample (User m) P} (log : Roster.Aligned v t.dag t.log)

def issuedAt (q : Nat) (v : BeeKEM.Sample (User m) P) (r : Nat) : Coord m q :=
  if r = 0 then .inl v.net.creator else
    match v.net.msg r with
    | .add b _ => .inl b
    | _ => .inr (Repeated.slot q r)

include log

theorem necessary_initial {x : User m} (need : RosterNeeds t.dag t.log i x) :
    Sum.inl x ∈ (insert 0 (t.dag.past (i.val+1))).image (issuedAt q v) := by
  obtain ⟨j,path,⟨u,up,_,_⟩,tag⟩ := need
  obtain ⟨mem,_⟩ := update_of_log log (Nat.succ_pos _) up
  have live := not_not.mp (mt (log.source_none (x := x) mem).mpr (by simp [tag]))
  obtain ⟨p,leaf⟩ := live
  obtain ⟨idx,held,key,eq⟩ := log.source_of_leaf mem leaf
  have cold : Archive.entry v.net idx = none := Option.some.inj (eq.symm.trans tag)
  cases idx with
  | zero =>
    have creator : x = v.net.creator := by
      by_contra ne
      simp [Network.personal,ne] at key
    exact Finset.mem_image.mpr ⟨0,Finset.mem_insert_self ..,by simp [issuedAt,creator]⟩
  | succ r =>
    obtain ⟨prev,given⟩ := issued_succ_iff.mp held
    have pos := log.positive r (v.closed _ mem prev)
    have past : r ∈ t.dag.past (i.val+1) :=
      before_of_before_at (log.graph ▸ prev) path.in_view
    refine Finset.mem_image.mpr ⟨r,Finset.mem_insert_of_mem past,?_⟩
    cases he : v.net.msg r <;>
      simp [he,Archive.entry,Network.isUpdate,Message.Rotates,Message.Adds,issuedAt,pos.ne'] at cold given ⊢
    exact given.symm

theorem necessary_history :
    necessary i t ⊆ (insert 0 (t.dag.past (i.val+1))).image (issuedAt q v) := by
  intro a mem
  obtain ⟨ne,yes⟩ := mem_necessary.mp mem
  rcases a with x|j
  · exact necessary_initial log (rosterLeast_initial.mp yes)
  have path := rosterLeast_row.mp yes
  have diff : j.val + 1 ≠ i.val + 1 := fun eq ↦ ne (congrArg Sum.inr (Fin.ext (Nat.succ.inj eq)))
  have past := (Finset.mem_insert.mp path.in_view).resolve_left diff
  rcases path.cases_tail with eq | ⟨_,_,u,b,_,_,_,up,_⟩
  · exact (ne (congrArg Sum.inr eq)).elim
  obtain ⟨seen,τ,sent⟩ := update_of_log log (Nat.succ_pos _) up
  refine Finset.mem_image.mpr ⟨j.val+1,Finset.mem_insert_of_mem past,?_⟩
  simp [issuedAt,(v.honest _ seen).2,sent,Action.send,slot_number]

theorem necessary_card (i : Slot q) :
    (necessary i t).card ≤ (insert 0 (t.dag.past (i.val+1))).card :=
  (Finset.card_le_card (necessary_history log)).trans Finset.card_image_le

theorem crossed_history {s : Schedule m q} {R : Nat} (hit : Crossed s R k i t) :
    R ≤ (t.dag.past (i.val+1)).card ∧ R ≤ i.val := by
  obtain ⟨E,card,_,right,ok⟩ := hit
  have le : E.card ≤ (necessary i t).card :=
    Finset.card_le_card_of_injOn Prod.snd (fun x mem ↦ (ok x mem).2.1) right
  have budget := le.trans (necessary_card log i)
  have first := budget.trans (Finset.card_insert_le ..)
  have sub : insert 0 (t.dag.past (i.val+1)) ⊆ Finset.range (i.val+1) := by
    intro r mem
    rcases Finset.mem_insert.mp mem with rfl | h
    · exact Finset.mem_range.mpr (Nat.succ_pos _)
    exact Finset.mem_range.mpr (t.dag.ranked h)
  have last := budget.trans (Finset.card_le_card sub)
  rw [Finset.card_range] at last
  omega

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShortActive

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

local notation "N" => v.net

def changes (v : BeeKEM.Sample (User m) P) (s : View) :=
  s.filter fun d ↦ v.net.isUpdate d = false

theorem add_change (seen : j ∈ s) (join : ((N).msg j).Adds b) : j ∈ changes v s := by
  refine mem_filter.mpr ⟨seen,?_⟩
  cases sent : (N).msg j <;> simp [sent,Message.Adds,Network.isUpdate] at join ⊢

theorem remove_change (seen : j ∈ s) (del : ((N).msg j).Removes b) : j ∈ changes v s := by
  refine mem_filter.mpr ⟨seen,?_⟩
  cases sent : (N).msg j <;> simp [sent,Message.Removes,Network.isUpdate] at del ⊢

theorem no_double (join : ((N).msg j).Adds a) (del : ((N).msg l).Removes b) : j ≠ l := by
  rintro rfl
  cases sent : (N).msg j <;> simp [sent,Message.Adds,Message.Removes] at join del

theorem same_invitee (one : ((N).msg j).Adds a) (two : ((N).msg j).Adds b) : a = b := by
  cases sent : (N).msg j <;> simp [sent,Message.Adds] at one two
  exact one.trans two.symm

theorem three {F : View} (hj : j ∈ F) (hl : l ∈ F) (hd : d ∈ F)
    (jl : j ≠ l) (jd : j ≠ d) (ld : l ≠ d) : 3 ≤ F.card := by
  have bound := card_le_card (show ({j,l,d} : View) ⊆ F from
    insert_subset hj (insert_subset hl (singleton_subset_iff.mpr hd)))
  simpa [jl,jd,ld] using bound

theorem invitation (seen : j ∈ v.seen) (join : ((N).msg j).Adds b) :
    let a := (v.ops j).author
    a ≠ b ∧ entered v ((N).dag.past j) a ∧
      (entered v ((N).dag.past j) b →
        ∃ d ∈ (N).dag.past j, ((N).msg d).Removes b) := by
  obtain ⟨enabled,sent⟩ := v.honest j seen
  rw [sent] at join
  cases act : v.ops j with
  | add a y p =>
    rw [act] at join enabled
    have eq : b = y := join
    subst y
    refine ⟨fun (eq : a = b) ↦ Option.ne_none_iff_exists'.mpr enabled.1 (eq.symm ▸ enabled.2),
      membership (v.closed j seen) enabled.1,fun on ↦ ?_⟩
    by_contra! keep
    exact Option.ne_none_iff_exists'.mpr (persists (v.closed j seen) on keep) enabled.2
  | _ => simp [act,Action.send,Message.Adds] at join

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

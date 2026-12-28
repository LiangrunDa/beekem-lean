module

public import Proofs.BeeKEM.Security.SelectLevelsFoldThinPeers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

open Neighborhood (Coord)
open Online

variable (log : Roster.Aligned v t.dag t.log) (sub : s ⊆ v.seen)
    (closed : v.net.dag.Closed s)
include log sub closed

theorem prior_invitation (hj : j ∈ s) (hl : l ∈ s) (lt : j < l) {τ : Tape P}
    (sent : v.ops j = .update b τ) (join : (v.net.msg l).Adds b) :
    2 ≤ (invitations t s).card := by
  have mem := (v.honest j (sub hj)).1
  rw [sent,Action.Enabled] at mem
  have earlier : ∃ d ∈ s, d < l ∧ ∃ x, (v.net.msg d).Adds x := by
    rcases membership (v.closed j (sub hj)) mem with founder|⟨d,hd,add⟩
    · obtain ⟨ne,who,_⟩ := invitation (sub hl) join
      obtain ⟨d,hd,add⟩ := who.resolve_left fun eq ↦ ne (eq.trans founder.symm)
      exact ⟨d,closed l hl hd,v.net.dag.ranked hd,_,add⟩
    exact ⟨d,closed j hj hd,(v.net.dag.ranked hd).trans lt,_,add⟩
  obtain ⟨d,hd,old,_,other⟩ := earlier
  have both : ({d,l} : View) ⊆ invitations t s :=
    insert_subset (invited.mpr ⟨hd,_,(joins_iff log (sub hd)).mp other⟩)
      (singleton_subset_iff.mpr (invited.mpr ⟨hl,b,(joins_iff log (sub hl)).mp join⟩))
  exact (card_pair old.ne).symm.trans_le (card_le_card both)

theorem thin_return (auth : Authored v.net v.ops v.seen)
    (up : IsUpdate t.log (i.val+1)) (few : thin i t s)
    (hj : j ∈ s) (hl : l ∈ s) (lt : j < l) (ne : j ≠ i.val+1)
    (own : Query.update b j ∈ t.log) (add : Query.add a b l ∈ t.log) : False := by
  have pos := log.positive _ (sub hj)
  obtain ⟨_,τ,sent⟩ := update_of_log log pos own
  have join := (log.add_iff (sub hl)).mp ⟨_,add⟩
  have two := prior_invitation log sub closed hj hl lt sent join
  have three := (return_cost sub closed auth hj hl lt sent join).trans
    (card_le_card (structural log sub))
  obtain ⟨_,target⟩ := up
  have four := other_count hj ne (update_event log pos own)
    (update_event log (Nat.succ_pos _) target)
  unfold thin at few
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

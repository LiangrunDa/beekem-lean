module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShortInvitation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

variable (sub : s ⊆ v.seen) (closed : v.net.dag.Closed s) (auth : Authored v.net v.ops v.seen)
include sub closed

theorem new_founder (hj : j ∈ s) (join : (v.net.msg j).Adds b) (founder : b = v.net.creator) :
    3 ≤ (changes v s).card := by
  obtain ⟨ne,who,prior⟩ := invitation (sub hj) join
  obtain ⟨l,hl,del⟩ := prior (.inl founder)
  obtain ⟨d,hd,other⟩ := who.resolve_left fun eq ↦ ne (eq.trans founder.symm)
  exact three (add_change hj join) (add_change (closed j hj hd) other)
    (remove_change (closed j hj hl) del) (v.net.dag.ranked hd).ne'
    (no_double join del) (no_double other del)

include auth in
theorem two_invitations (hj : j ∈ s) (hl : l ∈ s) (lt : j < l)
    (first : (v.net.msg j).Adds b) (last : (v.net.msg l).Adds b) :
    3 ≤ (changes v s).card := by
  have one := add_change hj first
  have two := add_change hl last
  by_contra few
  have only {e : Nat} (he : e ∈ s) (yes : (v.net.msg e).Adds b) :
      (v.ops e).author = v.net.creator := by
    obtain ⟨ne,who,_⟩ := invitation (sub he) yes
    rcases who with eq|⟨d,hd,other⟩
    · exact eq
    have diff {r : Nat} (same : (v.net.msg r).Adds b) : r ≠ d := by
      rintro rfl
      exact ne (same_invitee other same)
    exact (few (three one two (add_change (closed e he hd) other)
      lt.ne (diff first) (diff last))).elim
  have earlier := auth.order j (sub hj) l (sub hl) lt ((only hj first).trans (only hl last).symm)
  obtain ⟨d,hd,del⟩ := (invitation (sub hl) last).2.2 (.inr ⟨j,earlier,first⟩)
  exact few (three one two (remove_change (closed l hl hd) del)
    lt.ne (no_double first del) (no_double last del))

include auth in
theorem return_cost (hj : j ∈ s) (hl : l ∈ s) (lt : j < l) {τ : Tape P}
    (sent : v.ops j = .update b τ) (join : (v.net.msg l).Adds b) :
    3 ≤ (changes v s).card := by
  have mem := (v.honest _ (sub hj)).1
  rw [sent,Action.Enabled] at mem
  rcases membership (v.closed _ (sub hj)) mem with eq|⟨d,hd,first⟩
  · exact new_founder sub closed hl join eq
  exact two_invitations sub closed auth (closed _ hj hd) hl ((v.net.dag.ranked hd).trans lt)
    first join

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

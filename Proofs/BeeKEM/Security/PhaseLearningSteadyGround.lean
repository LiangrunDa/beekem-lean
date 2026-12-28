module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyFront
public import Proofs.BeeKEM.Security.GeneralRosterSources

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open IdealSecret SingleChallenge Wide Wide.Select Wide.Select.Common.Pack

variable {m q e : Nat} {i : Wide.Slot q} {g : DAG} {qs : List (Query (User m))}
    {b : User m} {P : Suite} {v : BeeKEM.Sample (User m) P}

structure Ground (t : Transcript (User m)) : Prop where
  serial : Serial 1 t.log
  positive : ∀ e, 0 < e → IsUpdate t.log e → ∀ j ∈ t.dag.past e, 0 < j
  prior : ∀ e, 0 < e → IsUpdate t.log e → ∀ b j, Roster.stamp t.dag t.log e b =
    some (j+1) → j ∈ t.dag.past e
  cold : ∀ e, 0 < e → IsUpdate t.log e → ∀ b, Roster.source t.dag t.log e b = some none →
    Entered t.log (t.dag.past e) b ∧ ¬ Renewed t.log (t.dag.past e) b

namespace Ground

theorem present (r : Roster.Aligned v g qs) (pos : 0 < e) (up : IsUpdate qs e) :
    e ∈ v.seen := by
  obtain ⟨u,hit⟩ := up
  exact ((r.records e pos (.update u)).mp (List.mem_filterMap.mpr ⟨_,hit,rfl⟩)).1

theorem stamped (r : Roster.Aligned v g qs) (mem : e ∈ v.seen) {j : Nat}
    (tag : Roster.stamp g qs e b = some (j+1)) : j ∈ g.past e := by
  have tie := r.tied mem b
  rw [tag] at tie
  cases eq : (v.net.materialize (v.net.dag.past e)).key b with
  | none => rw [eq] at tie; contradiction
  | some p =>
    rw [eq,Roster.Key] at tie
    rw [← r.graph]
    exact (issued_succ_iff.mp tie.1).1

theorem cold_label (r : Roster.Aligned v g qs) (log : Archive.PublicLog v g qs)
    (adds : RecordsAdds v.net v.seen qs) (mem : e ∈ v.seen)
    (create : Query.create v.net.creator 0 ∈ qs)
    (tag : Roster.source g qs e b = some none) :
    Entered qs (g.past e) b ∧ ¬ Renewed qs (g.past e) b := by
  have graph := r.graph
  subst g
  have live : (v.net.materialize (v.net.dag.past e)).Member b := by
    by_contra absent
    rw [r.source_none mem |>.mpr absent] at tag
    contradiction
  obtain ⟨p,key⟩ := live
  obtain ⟨idx,cur,eq⟩ := r.current_index mem key
  have old : ¬ Archive.Refreshed v.net (v.net.dag.past e) b 0 := by
    intro warm
    obtain ⟨_,_,_,_,later⟩ := warm.after cur
    rw [later,tag] at eq
    cases eq
  have bound : Origin.Bounded (v.seen.sup id) v :=
    fun j seen ↦ ⟨r.positive j seen,Nat.le_succ_of_le (Finset.le_sup (f := id) seen)⟩
  exact ⟨(entered_or_refreshed bound adds create mem ⟨p,key⟩).resolve_right old,
    fun h ↦ old (h.refreshed log adds (v.closed _ mem))⟩

variable {Ω : Type} {n : Nat}

theorem derived (D : Data (User m) Ω P n) (f : Transform Ω n) (A : Phase.Player (User m) P n)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n)) :
    Ground (Public.visible ((D.derived f).game.run A k w ω)) := by
  have r := Roster.aligned_derived D k ω w A f
  have log := Archive.public_log_derived D f k ω w A
  have adds : RecordsAdds (D.derivedFinal f A k w ω).net (D.derivedFinal f A k w ω).seen
      ((D.derived f).game.run A k w ω).log := by
    rw [Data.adapt_run, Data.adapt_final]
    exact (D.publishes.recorded _ k w _).1
  refine ⟨serial_derived D f A k w ω,(Timing.actual_derived D k ω w A f).past,?_,?_⟩
  · intro e pos up b j tag
    exact stamped r (present r pos up) tag
  intro e pos up b tag
  have mem := present r pos up
  exact cold_label r log adds mem (D.derived_creator k ω w A f ⟨_,mem⟩) tag

end Ground

end Proofs.BeeKEM.Security.Live.Phase.Learning

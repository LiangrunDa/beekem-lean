module

public import Proofs.BeeKEM.Security.SelectLevelsReview

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Lineage

open Timing Origin

variable {x : Draw P m q h} {hh : 0 < h}
    {v : BeeKEM.Sample (User m) P} {c j k : Nat} {qs : List (Query (User m))}
    {b u : User m} {τ : Tape P} {r : Option Nat}

theorem unique (ok : Allocated hh x v) (mem : c ∈ v.seen) (inj : Function.Injective (table x)) :
    Archive.UniqueEntry v.net (v.net.dag.atEvent c) b := by
  intro i hi l hl same
  have sub := v.net.dag.event_subset v.closed mem
  have left := issued_subset _ _ sub hi
  have right := issued_subset _ _ sub hl
  obtain ⟨p,pk⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
  have eq := (ok.leaf b i p left pk).symm.trans (ok.leaf b l p right (same.symm.trans pk))
  exact (ok.bound.injective hh (used_of_issued left) (used_of_issued right) (inj eq)).2

theorem current_index (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
    (current : Ancestor.Current v.net v.ops v.seen c b)
    (distinct : Archive.UniqueEntry v.net (v.net.dag.atEvent c) b)
    (edge : Archive.AncestorEntry v c b r) :
    ∃ idx p, CurrentIndex v.net (v.net.dag.atEvent c) b p idx ∧ Archive.entry v.net idx = r := by
  obtain ⟨idx,rfl,path⟩ := edge
  obtain ⟨p,⟨issued,key⟩,_⟩ := path.causal v.closed v.honest mem sent
  obtain ⟨n,now⟩ := CurrentIndex.of_leaf (v.net.dag.event_closed c)
    (fun i hi ↦ v.honest i (v.net.dag.event_subset v.closed mem hi)) (current idx p path key)
  exact ⟨n,p,now,distinct n now.issued idx issued (now.key.trans key.symm)⟩

variable (log : Roster.Aligned v v.net.dag qs) (mem : c ∈ v.seen)
    (sent : v.ops c = .update u τ)
    (current : Ancestor.Current v.net v.ops v.seen c b)
    (distinct : Archive.UniqueEntry v.net (v.net.dag.atEvent c) b)

include log mem sent current distinct in
theorem current_row (edge : Archive.AncestorEntry v c b (some j)) :
    Archive.LastRotation v.net.dag qs c b j := by
  obtain ⟨idx,p,now,eq⟩ := current_index mem sent current distinct edge
  obtain rfl := Archive.entry_some eq
  refine ⟨earlier mem sent edge,fun d inside up ↦ ?_⟩
  exact Nat.le_of_succ_le_succ (now.latest d inside
    ((log.rotate_iff (v.net.dag.event_subset v.closed mem inside)).mp up))

include log mem sent current distinct in
theorem current_initial (enrolled : Archive.EnrolledFirst v.net (v.net.dag.atEvent c) b)
    (edge : Archive.AncestorEntry v c b none) :
    ∀ j ∈ v.net.dag.atEvent c, Query.update b j ∉ qs := by
  obtain ⟨idx,p,now,eq⟩ := current_index mem sent current distinct edge
  intro j inside up
  have rot := (log.rotate_iff (v.net.dag.event_subset v.closed mem inside)).mp up
  exact (Archive.entry_early enrolled (Finset.Subset.refl _) now.issued eq j inside rot).not_ge
    (now.latest j inside rot)

def Latest (v : BeeKEM.Sample (User m) P) (c : Nat) (qs : List (Query (User m))) : Prop :=
  ∀ b s, Query.compromise b s ∈ qs →
    (Archive.AncestorEntry v c b none →
      (∃ o ∈ s, IsUpdate qs o) ∧ JoinsBefore v.net.dag qs c s b ∧
      ∀ j ∈ v.net.dag.atEvent c, Query.update b j ∉ qs) ∧
    ∀ j, Archive.AncestorEntry v c b (some j) → j ∈ s →
      Query.update b j ∈ qs → Archive.LastRotation v.net.dag qs c b j

theorem Latest.review (recent : Latest v c qs) : Review v c qs k := by
  intro b s leak
  obtain ⟨first,row⟩ := recent b s leak
  constructor
  · intro edge except
    obtain ⟨⟨o,seen,up⟩,order,none⟩ := first edge
    obtain ⟨j,inside,rot,_⟩ := allPCS_iff.mp (except.resolve_right (not_not.mpr order)) o seen up
    exact (none j inside rot).elim
  intro j edge seen up all
  obtain ⟨d,mem,rot,lt⟩ := all.later seen ⟨b,up⟩
  exact (lt.not_ge ((row j edge seen up).2 d mem rot)).elim

include log mem sent in
theorem latest_of_current (good : ∀ b s, Query.compromise b s ∈ qs →
    Ancestor.Current v.net v.ops v.seen c b ∧
    Archive.UniqueEntry v.net (v.net.dag.atEvent c) b ∧
    (Archive.AncestorEntry v c b none →
      Archive.EnrolledFirst v.net (v.net.dag.atEvent c) b ∧
        (∃ o ∈ s, IsUpdate qs o) ∧ JoinsBefore v.net.dag qs c s b)) :
    Latest v c qs := by
  intro b s leak
  obtain ⟨now,same,order⟩ := good b s leak
  refine ⟨?_,fun j edge _ _ ↦ current_row log mem sent now same edge⟩
  intro edge
  have ok := order edge
  exact ⟨ok.2.1,ok.2.2,current_initial log mem sent now same ok.1 edge⟩

end Lineage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

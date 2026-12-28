module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Forward

open IdealSecret SingleChallenge Wide Wide.Select Wide.Select.Timing
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune
open Phase.Learning.BatchFit.Prune.Filtered
open Common.Pack

variable {m q k d W n L : Nat} {i j a b : Wide.Slot q} {x : User m}
    {s : View} {t v : Trace m} {xs : Set (Trace m)} {use : Common.Access m}

structure Via (t : Trace m) (i a b : Wide.Slot q) : Prop where
  scope : a.val+1 ∈ t.dag.atEvent (i.val+1)
  relay : RosterRow t.dag t.log a b
  unread : ¬ Asked t.log (b.val+1)

theorem via (ask : Asked t.log (i.val+1)) (path : RosterDepends t.dag t.log i b)
    (off : ¬ Asked t.log (b.val+1)) : ∃ a, Via t i a b := by
  rcases path.cases_tail with eq | ⟨a,sub,edge⟩
  · exact (off (eq ▸ ask)).elim
  exact ⟨a,RosterDepends.in_view sub,edge,off⟩

def Ready (t : Trace m) (x : User m) (s : View) (j : Wide.Slot q) : Prop :=
  ∃ d, Witness t.dag t.log d x s ∧ j.val+1 ∈ t.dag.atEvent d

def Available (t : Trace m) (x : User m) (s : View) : Prop :=
  ∃ d, Witness t.dag t.log d x s ∧ JoinsBefore t.dag t.log d s x

theorem Ready.self (ask : Asked t.log (j.val+1)) (seen : j.val+1 ∈ s)
    (up : Query.update x (j.val+1) ∈ t.log) : Ready t x s j :=
  ⟨_,Witness.of_latest ask seen up (Archive.LastRotation.self _ _ _ _),
    Finset.mem_insert_self _ _⟩

theorem Ready.direct (log : Actual t.dag t.log) (ask : Asked t.log (b.val+1))
    (edge : RosterRow t.dag t.log b j) (seen : j.val+1 ∈ s)
    (up : Query.update x (j.val+1) ∈ t.log) : Ready t x s j :=
  ⟨_,Witness.of_row log ask edge.required seen up,Finset.mem_insert_of_mem edge.before⟩

theorem Ready.aged (ok : Ready t x s j) (log : Actual t.dag t.log)
    (safe : BeePred t.dag k t.log) (leak : Query.compromise x s ∈ t.log)
    (seen : j.val+1 ∈ s) (up : Query.update x (j.val+1) ∈ t.log) :
    k ≤ Scan.issuedAfter t.log s x (j.val+1) := by
  obtain ⟨_,w,old⟩ := ok
  refine le_trans ?_ Scan.later_le
  rw [Scan.later_eq]
  exact w.row_count log safe leak seen up old

theorem Available.aged (ok : Available t x s) (log : Actual t.dag t.log)
    (safe : BeePred t.dag k t.log) (leak : Query.compromise x s ∈ t.log) :
    k ≤ Scan.later t.log s x (Scan.lastAdd t.log s x) := by
  obtain ⟨_,w,old⟩ := ok
  rw [Scan.later_eq]
  exact w.leaf_count log safe leak old

def Rotations (t : Trace m) (x : User m) (s : View) (i : Wide.Slot q) : Prop :=
  Early t.dag t.log (i.val+1) s →
    ∀ a b, Via t i a b → ∀ j, RosterRow t.dag t.log b j →
      ¬ Asked t.log (j.val+1) → j.val+1 ∈ s → Query.update x (j.val+1) ∈ t.log →
        Ready t x s j

theorem Rotations.ready (ok : Rotations t x s i) (log : Actual t.dag t.log)
    (ask : Asked t.log (i.val+1)) (path : RosterDepends t.dag t.log i j)
    (seen : j.val+1 ∈ s) (up : Query.update x (j.val+1) ∈ t.log) : Ready t x s j := by
  by_cases early : Early t.dag t.log (i.val+1) s
  · by_cases target : Asked t.log (j.val+1)
    · exact Ready.self target seen up
    rcases path.cases_tail with eq | ⟨b,sub,edge⟩
    · exact (target (eq ▸ ask)).elim
    by_cases hit : Asked t.log (b.val+1)
    · exact Ready.direct log hit edge seen up
    obtain ⟨a,step⟩ := via ask sub hit
    exact ok early a b step j edge target seen up
  exact ⟨_,witness_of_not_early ask early,path.in_view⟩

def Initials (t : Trace m) (x : User m) (s : View) (i : Wide.Slot q) : Prop :=
  ∀ b, b.val+1 ∈ t.dag.atEvent (i.val+1) → RosterInitial t.dag t.log b x →
    (Asked t.log (b.val+1) ∨ ∃ a, Via t i a b) →
    Available t x s ∨
      ((∃ e ∈ s, IsUpdate t.log e) ∧ InOrder t.log s x ∧
       (Early t.dag t.log (i.val+1) s →
        Asked t.log (b.val+1) ∧ InOrder t.log (t.dag.past (b.val+1)) x))

theorem Initials.available (ok : Initials t x s i) (log : Actual t.dag t.log)
    (ask : Asked t.log (i.val+1)) (need : RosterNeeds t.dag t.log i x) :
    Available t x s := by
  obtain ⟨b,path,leaf⟩ := need
  rcases ok b path.in_view leaf (or_iff_not_imp_left.mpr (via ask path)) with
      done | ⟨seen,order,old⟩
  · exact done
  by_cases early : Early t.dag t.log (i.val+1) s
  · obtain ⟨hit,prior⟩ := old early
    exact ⟨_,Witness.of_initial log hit leaf.1 prior seen,order.before _ _⟩
  exact ⟨_,witness_of_not_early ask early,order.before _ _⟩

def Local (t : Trace m) (i : Wide.Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ t.log → Initials t x s i ∧ Rotations t x s i

theorem Local.wallet (ok : Local t i) (log : Actual t.dag t.log)
    (safe : BeePred t.dag k t.log) (ask : Asked t.log (i.val+1)) :
    (rosterLeast t.dag t.log i).OutsideWallet t.log k := by
  intro x s leak
  obtain ⟨init,rows⟩ := ok x s leak
  refine ⟨fun mark ↦ (init.available log ask (rosterLeast_initial.mp mark)).aged log safe leak,?_⟩
  intro j hit seen up
  exact (rows.ready log ask (rosterLeast_row.mp hit) seen up).aged log safe leak seen up

theorem clear {chosen : Wide.Slot q → Prop} (roots : Roots use t chosen)
    (log : Actual t.dag t.log) (safe : BeePred t.dag k t.log) (ok : ∀ i, chosen i → Local t i) :
    Common.clear q use k t = true :=
  roots.clear_iff.mpr fun i mem ↦
    (ok i mem).wallet log safe (Common.Targets.checkpoint (roots.target i mem)).1

end Observe.Windows.Cross.Projection.Forward

end Proofs.BeeKEM.Security.Live.Agreement

module

public import Proofs.BeeKEM.Security.LiveAdaptiveReaddRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Readd

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open Wave.Return (back removed)

variable [DecidableEq U]

structure Reached (I : Public.Inputs U P) (a b : U) (xs : List U) (p r : Nat) (watch : Watch)
    (g d : Public.Group U P) (tr : Transcript U) : Prop where
  timeline : Timeline I a b xs p g d
  graph : tr.dag = (final I r a b d).net.dag
  logged : tr.log = front a b xs p watch ++ log I r a b d

namespace Reached

variable {I : Public.Inputs U P} {a b y : U} {xs : List U} {p r i k : Nat}
    {watch : Watch} {g d : Public.Group U P} {tr : Transcript U}
    (ok : Reached I a b xs p r watch g d tr)

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length
local notation "z" => final I r a b d
local notation "returned" => back I b a d

include ok

theorem cycle_change :
    Rejoin.Change a (I.initial a) (e+(us).length) (z) := by
  rw [← ok.timeline.joined.rank]
  exact (Readd.cycle_change I (pair_of_timeline I ok.timeline)).retained
    ⟨rotate.seen I (returned) a r, rotate.old I (returned) a r⟩

theorem cycles :
    Query.remove b a (e+(us).length) ∈ tr.log ∧
    Query.add b a (e+(us).length + 1) ∈ tr.log ∧
    Query.deliver b ((removed b a d).count b+1) a ∈ tr.log := by
  have num : (removed b a d).rank = d.rank+1 := nextId_insert _
  rw [ok.logged, ← ok.timeline.joined.rank]
  simp [log, cycle, num]

omit ok in
theorem trail (I : Public.Inputs U P) (a b : U) (d : Public.Group U P) (r : Nat) :
    Recovery.Trail d (final I r a b d) :=
  (Rejoin.earlier I b a d).trans ⟨rotate.seen I (back I b a d) a r, rotate.old I (back I b a d) a r⟩

theorem event (hit : (y,i) ∈ (us).zipIdx e) :
    Query.update y i ∈ tr.log ∧ Query.challenge y (counter a e y) i ∈ tr.log := by
  have mem : ∀ q ∈ receipt y (counter a e y) i, q ∈ tr.log := by
    intro q h
    rw [ok.logged]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨(y,i), hit, h⟩)))
  exact ⟨mem _ List.mem_cons_self, mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem late :
    Query.compromise a ((z).inbox a) ∈ tr.log ∧
      Individual.Seen (us) e ((z).inbox a) := by
  have paired := pair_of_timeline I ok.timeline
  refine ⟨by rw [ok.logged]; simp [log], ?_⟩
  have seen : (returned).inbox a = (returned).seen := paired.merged I
  rw [final, rotate.inbox, seen]
  exact fun x j hit ↦ Finset.mem_union_left _
    ((Rejoin.earlier I b a d).seen (ok.timeline.joined.sent x j hit).1)

theorem safe (pos : 0 < k) (le : k ≤ r) : BeePred tr.dag k tr.log := by
  have batch : Individual.Batch a b xs p (records (counter a e) e (us)) :=
    ⟨List.forall₂_same.mpr (fun _ _ ↦ .same _)⟩
  intro u ctr num ask x v exp o ho
  have hit : (u,num) ∈ (us).zipIdx e := by
    rw [ok.logged, List.mem_append] at ask
    rcases ask with left | right
    · exact batch.classify ok.timeline.prepared.distinct left
    · simp [log, cycle] at right
      obtain ⟨_, _, eq⟩ := turns_only _ _ _ right
      contradiction
  rw [ok.logged, List.mem_append] at exp
  rcases exp with earlier | later
  · obtain ⟨who, j, _, bound, _, view⟩ :=
      batch.compromised ok.timeline.prepared.distinct earlier
    subst x v
    right; left
    have old := ok.timeline.trail.trans (trail I a b d r)
    refine ⟨p+3, ?_, ?_, Finset.mem_insert_of_mem ?_⟩
    · rw [ok.logged]; exact List.mem_append_left _ (batch.recovered watch)
    · rw [ok.graph, old.old.past _ ok.timeline.prepared.active, ok.timeline.prepared.prior]
      have low := Finset.mem_Ico.mp (ctou_seen ho).1
      exact Finset.mem_Ico.mpr (by omega)
    · have mem := ok.timeline.joined.sent _ _ hit
      rw [ok.graph, (trail I a b d r).old.past _ mem.1, mem.2.2]
      exact ok.timeline.prepared.active
  · simp [log, cycle] at later
    rcases later with turn | ⟨who,view⟩
    · obtain ⟨_, _, eq⟩ := turns_only _ _ _ turn
      contradiction
    subst x v
    have steps : ∀ j < r, Query.update a ((returned).rank+j) ∈ tr.log := by
      intro j lt
      rw [ok.logged]
      exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (turns_mem _ _ lt)))
    have covered : Rotated I (returned).seen a (returned).rank r (z) :=
      ⟨_, (pair_of_timeline I ok.timeline).merged I, rfl, Recovery.Trail.refl _, rfl⟩
    left
    rw [ok.graph] at ho ⊢
    exact covered.window.forward steps pos le
      ((Rejoin.earlier I b a d).seen (ok.timeline.joined.sent _ _ hit).1) ho

theorem scored (hit : (y,i) ∈ (us).zipIdx e) (pos : 0 < k) (le : k ≤ r)
    (guess : tr.guess = true) : Screen.Accept k (i-1) tr := by
  have low := (List.mem_zipIdx hit).1
  have num : i-1+1=i := by unfold target at low; omega
  refine ⟨⟨ok.safe pos le, guess⟩, ⟨y, counter a e y, ?_⟩, y, ?_⟩
  · rw [num]; exact (ok.event hit).2
  · rw [num]; exact (ok.event hit).1

end Reached

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Readd

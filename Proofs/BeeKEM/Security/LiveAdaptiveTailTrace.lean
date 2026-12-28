module

public import Proofs.BeeKEM.Security.LiveAdaptiveTailAllowed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable [DecidableEq U]

def journal (a b : U) (xs : List U) (p : Nat) (watch : Watch) (ys : List (Query U))
    (r : U → Nat) (leak : U → Bool) (z : Public.Group U P) :=
  let us := a :: b :: xs
  let e := target p xs.length
  head a b xs p watch ys ++ (moveLog r (e + us.length) us ++ exposeLog z (us.filter leak))

structure Completed (I : Public.Inputs U P) (a b : U) (xs : List U) (p : Nat) (watch : Watch)
    (g d : Public.Group U P) (ys : List (Query U)) (r : U → Nat) (leak : U → Bool)
    (tr : Transcript U) : Prop where
  timeline : Timeline I a b xs p g d
  batch : Batch a b xs p ys
  dag : tr.dag = (rolled I r d (a :: b :: xs)).net.dag
  log : tr.log = journal a b xs p watch ys r leak (rolled I r d (a :: b :: xs))

namespace Completed

variable {I : Public.Inputs U P} {a b x y : U} {xs : List U} {p i j : Nat}
    {watch : Watch} {g d : Public.Group U P} {ys : List (Query U)}
    {r : U → Nat} {leak : U → Bool} {tr : Transcript U}
    (h : Completed I a b xs p watch g d ys r leak tr)

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length
local notation "z" => rolled I r d (us)

include h

theorem prior (hit : (x,i) ∈ (us).zipIdx e) : tr.dag.past i = g.seen := by
  rw [h.dag]
  exact ((rolled.trail I r d (us)).old.past _ (h.timeline.joined.sent _ _ hit).1).trans
    (h.timeline.joined.sent _ _ hit).2.2

theorem repair_past : tr.dag.past (p+3) = Finset.Ico 1 (p+3) := by
  rw [h.dag]
  exact ((h.timeline.trail.trans (rolled.trail I r d (us))).old.past _
    h.timeline.prepared.active).trans h.timeline.prepared.prior

theorem parallel (first : (x,i) ∈ (us).zipIdx e) (last : (y,j) ∈ (us).zipIdx e) (ne : i ≠ j) :
    Concurrent tr.dag i j := by
  rw [Concurrent, h.prior first, h.prior last]
  exact ⟨ne, (h.timeline.joined.sent _ _ first).2.1, (h.timeline.joined.sent _ _ last).2.1⟩

theorem rotated (member : x ∈ us) :
    ∃ lo, Rotated I d.seen x lo (r x) (z) ∧
      ∀ j < r x, Query.update x (lo+j) ∈ tr.log := by
  obtain ⟨lo, done, sent⟩ := rolled.every I r h.timeline.prepared.distinct h.timeline.joined.synced member
  rw [h.timeline.joined.rank] at sent
  rw [h.log]
  exact ⟨lo, done, fun j lt ↦ List.mem_append_right _
    (List.mem_append_left _ (sent j lt))⟩

theorem seen (member : x ∈ us) : Seen (us) e ((z).inbox x) := by
  obtain ⟨_, done, _⟩ := h.rotated member
  rw [done.window.view]
  exact fun u op hit ↦ Finset.mem_union_left _ (h.timeline.joined.sent u op hit).1

theorem valid : Valid a b xs p watch tr := by
  refine h.batch.valid h.timeline.prepared.distinct h.log ?_ ?_
  · intro q mem
    rcases List.mem_append.mp mem with move | late
    · obtain ⟨_, _, lt, rfl⟩ := moves_only move
      exact .inr lt
    · obtain ⟨_, inside, rfl⟩ := List.mem_map.mp late
      exact h.seen (List.mem_filter.mp inside).1
  · intro u i hit
    rw [h.prior hit]
    exact h.timeline.prepared.active

theorem posted (hit : (x,i) ∈ (us).zipIdx e) : Query.update x i ∈ tr.log := by
  rw [h.log]
  exact List.mem_append_left _ (h.batch.event watch hit)

theorem early : Query.compromise a (earlyView (p+1)) ∈ tr.log := by
  rw [h.log]
  exact List.mem_append_left _ (h.batch.initial watch)

theorem exposed {v : View} : Query.compromise x v ∈ tr.log →
    Previous a p watch x v ∨ x ∈ us ∧ leak x = true ∧ v = (z).inbox x := by
  rw [h.log]
  intro hit
  rcases List.mem_append.mp hit with before | after
  · exact .inl (h.batch.compromised h.timeline.prepared.distinct before)
  rcases List.mem_append.mp after with move | late
  · obtain ⟨_, _, _, no⟩ := moves_only move
    contradiction
  obtain ⟨_, inside, eq⟩ := List.mem_map.mp late
  obtain ⟨rfl, rfl⟩ := Query.compromise.inj eq
  exact .inr ⟨(List.mem_filter.mp inside).1, (List.mem_filter.mp inside).2, rfl⟩

theorem late (member : x ∈ us) (selected : leak x = true) :
    Query.compromise x ((z).inbox x) ∈ tr.log := by
  rw [h.log]
  exact List.mem_append_right _ (List.mem_append_right _
    (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨member, selected⟩, rfl⟩))

theorem late_iff :
    (∃ v, Query.compromise x v ∈ tr.log ∧ Seen (us) e v) ↔ x ∈ us ∧ leak x = true := by
  refine ⟨?_, fun hit ↦ ⟨_, h.late hit.1 hit.2, h.seen hit.1⟩⟩
  rintro ⟨v, hit, all⟩
  rcases h.exposed hit with ⟨_, j, _, bound, _, rfl⟩ | ⟨mem, yes, _⟩
  · have early := (Finset.mem_Ico.mp (all a e List.mem_cons_self)).2
    unfold target at early
    omega
  · exact ⟨mem, yes⟩

end Completed

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual

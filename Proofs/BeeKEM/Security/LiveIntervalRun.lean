module

public import Proofs.BeeKEM.Security.LiveIntervalFork

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery

open Live.Wave

variable {U : Type} {P : Suite}

def phase (a b : U) (xs : List U) (p : Nat) (watch : Watch) :=
  let e := target p xs.length
  setup a b p watch xs ++ pair a b e ++ exchange a b xs e

def phaseLog (a b : U) (xs : List U) (p : Nat) (watch : Watch) :=
  let e := target p xs.length
  setupLog a b p watch xs ++ pairLog a b e ++ exchangeLog a b xs e

def requests (a b : U) (xs : List U) (p r : Nat) (watch : Watch) :=
  phase a b xs p watch ++ steps a r ++ steps b r ++ close a b

def log (a b : U) (xs : List U) (p r : Nat) (watch : Watch) (sa sb : View) :=
  let e := target p xs.length
  phaseLog a b xs p watch ++ turns a (e+2) r ++ turns b (e+2+r) r ++
    [.compromise a sa, .compromise b sb]

variable [DecidableEq U] {a b : U} {g d : Public.Group U P} {xs : List U} {v : View}
    (I : Public.Inputs U P) (r : Nat)

namespace Joined

variable {e : Nat} (h : Joined a b xs v e g)

include h

theorem aWindow : Window (finish I a b g r).net.dag g.seen ((finish I a b g r).inbox a)
    (e+2) r := by
  have ne : a ≠ b := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  have eq : g.rank = e+2 := h.next
  rw [← eq]
  refine ⟨?_, fun j lt ↦ ?_⟩
  · rw [finish, rotate.other _ _ _ _ ne, rotate.inbox, h.sync a List.mem_cons_self]
  · have left := rotate.past I g a lt
    rw [h.sync a List.mem_cons_self] at left
    exact ((rotate.old I _ b r).past _ (rotate.issued I g a lt)).trans left

theorem bWindow : Window (finish I a b g r).net.dag g.seen ((finish I a b g r).inbox b)
    (e+2+r) r := by
  have ne : b ≠ a := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  have eq : (rotate I g a r).rank = e+2+r :=
    (rotate.rank I g a r).trans (congrArg (· + r) h.next)
  have initial : (rotate I g a r).inbox b = g.seen :=
    (rotate.other I g a r ne).trans (h.sync b (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [← eq, finish, rotate.inbox, initial]
  refine ⟨rfl, fun j lt ↦ ?_⟩
  rw [rotate.past I _ b lt, initial]

theorem concurrent :
    Concurrent (finish I a b g r).net.dag e (e+1) := by
  have kept := finish.old I a b g r
  rw [Concurrent, kept.past _ h.firstMem, kept.past _ h.secondMem]
  exact h.toParallel.concurrent

theorem laterHeights :
    let N := (finish I a b g r).net
    (N.materialize (N.dag.past e)).depth = Nat.clog 2 (xs.length+3) ∧
    (N.materialize (N.dag.past (e+1))).depth = Nat.clog 2 (xs.length+3) :=
  ⟨(congrArg Tree.depth (finish.earlier I a b g r h.firstMem)).trans h.toParallel.height.1,
    (congrArg Tree.depth (finish.earlier I a b g r h.secondMem)).trans h.toParallel.height.2⟩

end Joined

theorem endgame (k p r : Nat) (watch : Watch) (h : Joined a b xs v (target p xs.length) g)
    (start : Run I k (none, ∅) (phase a b xs p watch)
      (some g, used a b (target p xs.length)) (phaseLog a b xs p watch)) :
    let d := finish I a b g r
    Run I k (none, ∅) (requests a b xs p r watch) (some d, used a b (target p xs.length))
      (log a b xs p r watch (d.inbox a) (d.inbox b)) := by
  let us := used a b (target p xs.length)
  have ha : a ∈ a :: b :: xs := List.mem_cons_self
  have hb : b ∈ a :: b :: xs := List.mem_cons_of_mem _ List.mem_cons_self
  have left := rotate.run I k us h.toFixed ha r
  have right := rotate.run I k us (rotate.fixed I h.toFixed ha r) hb r
  rw [h.next] at left
  rw [rotate.rank, h.next] at right
  let d := finish I a b g r
  have last : Run I k (some d, us) (close a b) (some d, us)
      [.compromise a (d.inbox a), .compromise b (d.inbox b)] := ⟨rfl, rfl⟩
  exact ((start.append left).append right).append last

structure Timeline (I : Public.Inputs U P) (a b : U) (xs : List U) (p r : Nat)
    (g d : Public.Group U P) : Prop where
  prepared : Prepared a b xs p g
  synced : Joined a b xs g.seen (target p xs.length) d
  trail : Recovery.Trail g (finish I a b d r)

theorem run (k p r : Nat) (watch : Watch) (good : (a :: b :: xs).Nodup) :
    ∃ g d, Timeline I a b xs p r g d ∧
    let z := finish I a b d r
    Run I k (none, ∅) (requests a b xs p r watch) (some z, used a b (target p xs.length))
      (log a b xs p r watch (z.inbox a) (z.inbox b)) := by
  obtain ⟨g, start, h⟩ := prepare I k p watch good
  obtain ⟨j, first, pending⟩ := fork I k h
  obtain ⟨d, exchange, done⟩ := join I k pending
  have trace := endgame I k p r watch done ((start.append first).append exchange)
  have earlier : Recovery.Trail g d := Recovery.Trail.of_feed I k g ∅ (first.append exchange).state
  have after : Recovery.Trail d (finish I a b d r) := ⟨finish.seen I a b d r, finish.old I a b d r⟩
  exact ⟨g, d, ⟨h, done, earlier.trans after⟩, trace⟩

namespace Timeline

variable {I r} {p c : Nat} (h : Timeline I a b xs p r g d)

include h

local notation "z" => finish I a b d r

theorem prior (which : c = target p xs.length ∨ c = target p xs.length + 1) :
    (z).net.dag.past c = g.seen := by
  have keep := finish.old I a b d r
  rcases which with rfl | rfl
  · exact (keep.past _ h.synced.firstMem).trans h.synced.left
  · exact (keep.past _ h.synced.secondMem).trans h.synced.right

theorem healing (which : c = target p xs.length ∨ c = target p xs.length + 1) :
    p+3 ∈ (z).net.dag.past c := by
  rw [h.prior which]
  exact h.prepared.active

theorem repair_past : (z).net.dag.past (p+3) = Finset.Ico 1 (p+3) :=
  (h.trail.old.past _ h.prepared.active).trans h.prepared.prior

theorem repair_depth : ((z).net.materialize ((z).net.dag.past (p+3))).depth = 2 := by
  rw [h.trail.old.past _ h.prepared.active,
    (h.trail.old.restrict (g.closed _ h.prepared.active)).materialize]
  exact h.prepared.depth

theorem early_past (j : Nat) (pos : 0 < j) (up : j ≤ p+1) :
    (z).net.dag.past j = Finset.Ico 1 j := by
  have hj : j ∈ g.seen := g.closed _ h.prepared.active (by
    rw [h.prepared.prior]
    exact Finset.mem_Ico.mpr (by omega))
  exact (h.trail.old.past j hj).trans (h.prepared.early j pos up)

end Timeline

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery

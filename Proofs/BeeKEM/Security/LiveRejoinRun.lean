module

public import Proofs.BeeKEM.Security.LiveRejoinParallel

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin

open Live.Wave

variable {U : Type} {P : Suite}

def index (p m l : Nat) := target p m + 2*l

def phase (a b : U) (xs : List U) (p l : Nat) (watch : Watch) :=
  let e := index p xs.length l
  setup a b p watch xs ++ cycles a b (target p xs.length) l ++ pair a b e ++ exchange a b [] e

def phaseLog (a b : U) (xs : List U) (p l : Nat) (watch : Watch) :=
  let e := index p xs.length l
  setupLog a b p watch xs ++ cyclesLog a b (target p xs.length) l ++
    pairLog a b e ++ exchangeLog a b [] e

def requests (a b : U) (xs : List U) (p l r : Nat) (watch : Watch) :=
  phase a b xs p l watch ++ steps a r ++ steps b r ++ close a b

def log (a b : U) (xs : List U) (p l r : Nat) (watch : Watch) (sa sb : View) :=
  let e := index p xs.length l
  phaseLog a b xs p l watch ++ turns a (e+2) r ++ turns b (e+2+r) r ++
    [.compromise a sa, .compromise b sb]

variable [DecidableEq U] {a b : U} {g d : Public.Group U P} {xs : List U} {v : View}
    (I : Public.Inputs U P)

theorem endgame (k p l r : Nat) (watch : Watch) (h : Joined a b [] v (index p xs.length l) g)
    (start : Run I k (none, ∅) (phase a b xs p l watch)
      (some g, used a b (index p xs.length l)) (phaseLog a b xs p l watch)) :
    let d := finish I a b g r
    Run I k (none, ∅) (requests a b xs p l r watch) (some d, used a b (index p xs.length l))
      (log a b xs p l r watch (d.inbox a) (d.inbox b)) := by
  let us := used a b (index p xs.length l)
  have ha : a ∈ [a,b] := List.mem_cons_self
  have hb : b ∈ [a,b] := List.mem_cons_of_mem _ List.mem_cons_self
  have left := Active.rotations I k us h.toActive ha r
  have right := Active.rotations I k us (Active.rotated I h.toActive ha r) hb r
  rw [h.next] at left
  rw [rotate.rank, h.next] at right
  let d := finish I a b g r
  have last : Run I k (some d, us) (close a b) (some d, us)
      [.compromise a (d.inbox a), .compromise b (d.inbox b)] := ⟨rfl, rfl⟩
  exact ((start.append left).append right).append last

structure Timeline (I : Public.Inputs U P) (a b : U) (xs : List U) (p l r : Nat)
    (g d : Public.Group U P) : Prop where
  prepared : Prepared a b xs p g
  synced : Joined a b [] (loop I a b g l).seen (index p xs.length l) d
  trail : Recovery.Trail (loop I a b g l) (finish I a b d r)

theorem run (k p l r : Nat) (watch : Watch) (good : (a :: b :: xs).Nodup) :
    ∃ g d, Timeline I a b xs p l r g d ∧
    let z := finish I a b d r
    Run I k (none, ∅) (requests a b xs p l r watch) (some z, used a b (index p xs.length l))
      (log a b xs p l r watch (z.inbox a) (z.inbox b)) := by
  obtain ⟨g, start, h⟩ := prepare I k p watch good
  have swaps := loop.trace I k (prepared h) l
  rw [h.rank] at swaps
  let bgn := loop I a b g l
  have num : bgn.rank = index p xs.length l := by rw [loop.rank, h.rank]; rfl
  obtain ⟨j, first, pending⟩ := (loop.ready I (prepared h) l).fork I k num
  obtain ⟨d, exchange, done⟩ := join I k pending
  have trace := endgame I k p l r watch done (((start.append swaps).append first).append exchange)
  have initial : Recovery.Trail bgn d := Recovery.Trail.of_feed I k bgn ∅ (first.append exchange).state
  have after : Recovery.Trail d (finish I a b d r) := ⟨finish.seen I a b d r, finish.old I a b d r⟩
  exact ⟨g, d, ⟨h, done, initial.trans after⟩, trace⟩

namespace Timeline

variable {I} {p l r c : Nat} (h : Timeline I a b xs p l r g d)

include h

local notation "z" => finish I a b d r
local notation "e" => index p xs.length l
local notation "start" => loop I a b g l

theorem prior (which : c = e ∨ c = e+1) : (z).net.dag.past c = (start).seen := by
  have keep := finish.old I a b d r
  rcases which with rfl | rfl
  · exact (keep.past _ h.synced.firstMem).trans h.synced.left
  · exact (keep.past _ h.synced.secondMem).trans h.synced.right

theorem healing (which : c = e ∨ c = e+1) : p+3 ∈ (z).net.dag.past c := by
  rw [h.prior which]
  exact (loop.trail I a b g l).seen h.prepared.active

theorem history : Recovery.Trail g (z) := (loop.trail I a b g l).trans h.trail

theorem repair_past : (z).net.dag.past (p+3) = Finset.Ico 1 (p+3) :=
  (h.history.old.past _ h.prepared.active).trans h.prepared.prior

theorem repair_depth : ((z).net.materialize ((z).net.dag.past (p+3))).depth = 2 := by
  rw [h.history.old.past _ h.prepared.active,
    (h.history.old.restrict (g.closed _ h.prepared.active)).materialize]
  exact h.prepared.depth

theorem height (which : c = e ∨ c = e+1) :
    ((z).net.materialize ((z).net.dag.past c)).depth = Nat.clog 2 (xs.length+3+l) := by
  have occ := loop.size I (Rejoin.prepared h.prepared) l
  rw [h.prior which, h.trail.old.materialize, (materialize_fits _ _).height,
    show occupied ((start).net.materialize (start).seen) = _ from occ, h.prepared.size]
  rw [List.length_cons]
  congr 1
  omega

theorem change {j : Nat} (lt : j < l) :
    Change b (I.initial b) (target p xs.length + 2*j) (z) := by
  have hc := loop.changed I (Rejoin.prepared h.prepared) lt
  rw [h.prepared.rank] at hc
  exact hc.retained h.trail

theorem submitted {j : Nat} (lt : j < l) (which : c = e ∨ c = e+1) :
    target p xs.length + 2*j + 1 ∈ (z).net.dag.past c := by
  have hc := loop.changed I (Rejoin.prepared h.prepared) lt
  rw [h.prepared.rank] at hc
  rw [h.prior which]
  exact hc.readded

end Timeline

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin

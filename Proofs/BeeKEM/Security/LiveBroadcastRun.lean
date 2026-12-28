module

public import Proofs.BeeKEM.Security.LiveBroadcastRotate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast

open Live.Wave

variable {U : Type} {P : Suite}

variable [DecidableEq U] {a b : U} {xs : List U} {p c : Nat}
    {I : Public.Inputs U P} {g d : Public.Group U P}

def session (a b : U) (xs : List U) (p r : Nat) (watch : Watch) : List (Request U) :=
  let us := a :: b :: xs
  let e := target p xs.length
  let ctr := counter a e
  setup a b p watch xs ++ (send ctr us ++ relay us ctr (us.zipIdx e)) ++ moves r us

def sessionLog (a b : U) (xs : List U) (p r : Nat) (watch : Watch) : List (Query U) :=
  let us := a :: b :: xs
  let e := target p xs.length
  let ctr := counter a e
  setupLog a b p watch xs ++ (records ctr e us ++ relayLog us ctr (us.zipIdx e)) ++
    moveLog r (e+us.length) us

def requests (a b : U) (xs : List U) (p r : Nat) (watch : Watch) :=
  session a b xs p r watch ++ expose (a :: b :: xs)

def log (a b : U) (xs : List U) (p r : Nat) (watch : Watch) (z : Public.Group U P) :=
  sessionLog a b xs p r watch ++ exposeLog z (a :: b :: xs)

structure Timeline (I : Public.Inputs U P) (a b : U) (xs : List U) (p : Nat)
    (g d : Public.Group U P) : Prop where
  prepared : Prepared a b xs p g
  joined : Joined g.seen (a :: b :: xs) (target p xs.length) d
  trail : Recovery.Trail g d

theorem run (I : Public.Inputs U P) (k p r : Nat) (watch : Watch) (good : (a :: b :: xs).Nodup) :
    ∃ g d, Timeline I a b xs p g d ∧
    let us := a :: b :: xs
    let z := rolled I r d us
    let used := spent (counter a (target p xs.length)) us
    Run I k (none, ∅) (session a b xs p r watch) (some z, used)
      (sessionLog a b xs p r watch) ∧
    Run I k (none, ∅) (requests a b xs p r watch) (some z, used)
      (log a b xs p r watch z) := by
  let us := a :: b :: xs
  let e := target p xs.length
  let used := spent (counter a e) us
  obtain ⟨g, start, ready⟩ := prepare I k p watch good
  obtain ⟨d, sync, joined⟩ := before I k ready
  have old : Recovery.Trail g d := Recovery.Trail.of_feed I k g ∅ sync.state
  have next := rolled.run I k used r joined.active (List.Subset.refl us)
  rw [joined.rank] at next
  have all := (start.append sync).append next
  exact ⟨g, d, ⟨ready, joined, old⟩, all, all.append (expose_run I k used _ _)⟩

namespace Timeline

variable (h : Timeline I a b xs p g d) (r : Nat)

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length
local notation "z" => rolled I r d (us)

include h

theorem history : Recovery.Trail g (z) := h.trail.trans (rolled.trail I r d _)

theorem repair_past : (z).net.dag.past (p+3) = Finset.Ico 1 (p+3) :=
  ((h.history r).old.past _ h.prepared.active).trans h.prepared.prior

theorem repair_depth : ((z).net.materialize ((z).net.dag.past (p+3))).depth = 2 := by
  rw [(h.history r).old.past _ h.prepared.active,
    ((h.history r).old.restrict (g.closed _ h.prepared.active)).materialize]
  exact h.prepared.depth

theorem prior {u : U} (mem : (u,c) ∈ (us).zipIdx e) : (z).net.dag.past c = g.seen :=
  ((rolled.trail I r d (us)).old.past _ (h.joined.sent _ _ mem).1).trans
    (h.joined.sent _ _ mem).2.2

theorem height {u : U} (mem : (u,c) ∈ (us).zipIdx e) :
    ((z).net.materialize ((z).net.dag.past c)).depth = Nat.clog 2 (xs.length+3) := by
  rw [h.prior r mem, (h.history r).old.materialize]
  have depth := h.prepared.toLeader.height
  rw [h.prepared.toLeader.leader_view] at depth
  exact depth

theorem parallel {u x : U} {j : Nat} (left : (u,c) ∈ (us).zipIdx e)
    (right : (x,j) ∈ (us).zipIdx e) (ne : c ≠ j) :
    Concurrent (z).net.dag c j := by
  rw [Concurrent, h.prior r left, h.prior r right]
  exact ⟨ne, (h.joined.sent _ _ left).2.1, (h.joined.sent _ _ right).2.1⟩

theorem rotated {x : U} (mem : x ∈ us) (watch : Watch) :
    ∃ lo, Rotated I d.seen x lo r (z) ∧
      ∀ j < r, Query.update x (lo+j) ∈ log a b xs p r watch (z) := by
  obtain ⟨lo, ready, issued⟩ := rolled.every I r h.prepared.distinct h.joined.synced mem
  rw [h.joined.rank] at issued
  exact ⟨lo, ready, fun _ lt ↦ List.mem_append_left _ (List.mem_append_right _ (issued _ lt))⟩

theorem all_seen {u x : U} (sent : (u,c) ∈ (us).zipIdx e) (mem : x ∈ us) :
    c ∈ (z).inbox x := by
  obtain ⟨_, ok, _⟩ := h.rotated r mem (fun _ ↦ false)
  rw [ok.window.view]
  exact Finset.mem_union_left _ (h.joined.sent _ _ sent).1

end Timeline

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast

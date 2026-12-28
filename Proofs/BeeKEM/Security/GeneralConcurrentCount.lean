module

public import Proofs.BeeKEM.Security.GeneralSelectLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

open IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n k c i ctr : Nat} {x a : U} {s : View}
  {g : DAG} {qs : List (Query U)}

def ComparableIn (g : DAG) (qs : List (Query U)) (x : U) (s : View) (i : Nat) : Prop :=
  ∀ j ∈ s, Query.update x j ∈ qs → i ∈ g.atEvent j ∨ j ∈ g.atEvent i

theorem ComparableIn.before (ordered : ComparableIn g qs x s i)
    {j : Nat} (seen : j ∈ s) (rot : Query.update x j ∈ qs) (diff : j ∉ g.atEvent i) :
    i ∈ g.past j := by
  have left := (ordered j seen rot).resolve_right diff
  exact (Finset.mem_insert.mp left).resolve_left fun eq ↦
    diff (Finset.mem_insert.mpr (.inl eq.symm))

theorem count_seen (safe : BeePred g k qs) (challenge : Query.challenge a ctr c ∈ qs)
    (up : IsUpdate qs c) (leak : Query.compromise x s ∈ qs)
    (closed : g.Closed s) (ordered : ComparableIn g qs x s i)
    (seen : c ∈ s) (notAfter : c ∉ g.past i) :
    k ≤ ((Security.rotations qs s x).filter (i < ·)).card := by
  obtain ⟨o, ho, sub⟩ := ctou_covers (g := g) seen up
  have cases := safe.classify challenge leak ho
  have before := (Finset.mem_insert.mp sub).resolve_left cases.2.2.2
  obtain ⟨pos, f, chain, first, last⟩ := cases.1.mp before
  have current := g.event_subset closed (ctou_seen ho).1 (chain.before_end pos last ⟨0,pos⟩)
  exact chain.many_after closed (ctou_seen ho).1 pos last (ordered.before current
    (chain.present _) (fun later ↦ notAfter (before_of_before_at first later)))

theorem count_advanced (safe : BeePred g k qs) (challenge : Query.challenge a ctr c ∈ qs)
    (leak : Query.compromise x s ∈ qs)
    (closed : g.Closed s) (ordered : ComparableIn g qs x s i)
    (advanced : Advanced g qs k c s) (early : i ∈ g.atEvent c) :
    k ≤ ((Security.rotations qs s x).filter (i < ·)).card := by
  by_cases pos : 0 < k
  · obtain ⟨o, ho, never⟩ := advanced.successor pos
    have mem := (ctou_seen ho).1
    rcases safe a ctr c challenge x s leak o ho with fsu | pcs | cfs
    · obtain ⟨_, f, chain, first, last⟩ := fsu
      exact chain.many_after closed mem pos last (before_of_at_before early first)
    · exact (never pcs.before).elim
    · obtain ⟨_, f, chain, last, first, _⟩ := cfs
      have present := g.event_subset closed mem (chain.before_end pos last ⟨0,pos⟩)
      apply chain.many_after closed mem pos last
      apply ordered.before present (chain.present _)
      intro earlier
      have sub := g.event_subset (g.event_closed c) early earlier
      exact (Finset.mem_insert.mp sub).elim (Ne.symm first.1) first.2.2
  · exact (Nat.eq_zero_of_not_pos pos).le.trans (Nat.zero_le _)

variable [DecidableEq U] (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n))
  (w : Nat → Bool) (A : Game.Player U (Response U P n))

local notation "t" => Game.run (Source.game (Controller.source (Data.controller D))) A k w ω

theorem comparable (leak : Query.compromise x s ∈ (t).log) (hi : i ∈ s)
    (rot : Query.update x i ∈ (t).log) : ComparableIn (t).dag (t).log x s i := by
  have view := view_of_compromise D k ω w A leak
  rw [← D.controller.final_graph]
  exact fun j hj up ↦ ordered D k ω w A x i j
    (operationLog.update.mpr ⟨rot, view.1 hi⟩) (operationLog.update.mpr ⟨up, view.1 hj⟩)

theorem closed_of_leak (leak : Query.compromise x s ∈ (t).log) :
    (t).dag.Closed s := by
  rw [← D.controller.final_graph]
  exact (view_of_compromise D k ω w A leak).2

end Proofs.BeeKEM.Security.Live.Archive

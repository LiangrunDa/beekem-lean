module

public import Proofs.BeeKEM.Security.GeneralConcurrentCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h L k c ctr : Nat} {M : Mask m q}
  {g : DAG} {qs : List (Query (User m))} {a : User m}

def Mask.Timed (M : Mask m q) (g : DAG) (qs : List (Query (User m))) (k c : Nat) : Prop :=
  (∀ x, M.initial x = true → Archive.InitialGone qs k c x) ∧
  ∀ i, M.row i = true → ∀ x s, Query.compromise x s ∈ qs → i.val+1 ∈ s →
    Query.update x (i.val+1) ∈ qs →
      (c ∈ s ∧ c ∉ g.past (i.val+1)) ∨
      (i.val+1 ∈ g.atEvent c ∧ Archive.Advanced g qs k c s) ∨
      Archive.LastRotation g qs c x (i.val+1) ∨
      k ≤ ((Security.rotations qs s x).filter (i.val+1 < ·)).card

theorem Mask.Safe.timed (ok : M.Safe g qs k c) : M.Timed g qs k c := by
  refine ⟨ok.1, ?_⟩
  intro i mark x s leak seen rot
  rcases ok.2 i mark x s leak seen rot with ⟨le, hc⟩ | rest
  · exact .inl ⟨hc, fun past ↦ le.not_gt (g.ranked past)⟩
  · exact .inr (.inr rest)

theorem Mask.Timed.of_arrived (init : ∀ x, M.initial x = true → Archive.InitialGone qs k c x)
    (prior : ∀ i, M.row i = true → c ∉ g.past (i.val+1))
    (arrived : ∀ x s, Query.compromise x s ∈ qs →
      ∀ i, M.row i = true → i.val+1 ∈ s → Query.update x (i.val+1) ∈ qs → c ∈ s) :
    M.Timed g qs k c :=
  ⟨init, fun i marked x s leak hi rot ↦
    .inl ⟨arrived x s leak i marked hi rot, prior i marked⟩⟩

section Actual

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
  (k : Nat) (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "A" => Data.adapt D f k x w B
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w (x,y)

theorem safe_of_timed (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr c ∈ (run).log) (up : IsUpdate (run).log c)
    (ok : M.Timed (run).dag (run).log k c) :
    M.Safe (run).dag (run).log k c := by
  rw [Data.adapt_run] at safe challenge up ok ⊢
  refine ⟨ok.1, ?_⟩
  intro i marked b s leak seen rot
  have closed := Archive.closed_of_leak D k (x,y) w A leak
  have order := Archive.comparable D k (x,y) w A leak seen rot
  right
  rcases ok.2 i marked b s leak seen rot with ⟨hc, prior⟩ | ⟨early, advanced⟩ | rest
  · exact .inr (Archive.count_seen safe challenge up leak closed order hc prior)
  · exact .inr (Archive.count_advanced safe challenge leak closed order advanced early)
  · exact rest

end Actual

variable (F : Plan m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (B : Player P n m) (k : Nat) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "run" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)
local notation "final" => Data.derivedFinal D f B k (fun _ ↦ false)

theorem ready_of_timed (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i r y, accept F.part k i r (Public.visible (run (x,y))) →
      (F.mask i r).Sources x (final (x,y)) ∧
        (F.mask i r).Timed (run (x,y)).dag (run (x,y)).log k (i.val+1)) :
    Ready F hh K e f B k x := by
  apply ready_of_sources F hh K e f B k x limit room
  intro i r y score
  obtain ⟨src, timed⟩ := cover i r y score
  obtain ⟨a, j, challenge⟩ := score.1.2.1
  exact ⟨src, safe_of_timed hh K e f k x y (fun _ ↦ false) B
    score.1.1.1 challenge score.1.2.2 timed⟩

theorem ready_of_timed_log (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i r y, accept F.part k i r (Public.visible (run (x,y))) →
      (F.mask i r).Past (run (x,y)).dag (run (x,y)).log ∧
        (F.mask i r).Timed (run (x,y)).dag (run (x,y)).log k (i.val+1)) :
    Ready F hh K e f B k x := by
  apply ready_of_log F hh K e f B k x limit room
  intro i r y score
  obtain ⟨past, timed⟩ := cover i r y score
  obtain ⟨a, j, challenge⟩ := score.1.2.1
  exact ⟨past, safe_of_timed hh K e f k x y (fun _ ↦ false) B
    score.1.1.1 challenge score.1.2.2 timed⟩

end Proofs.BeeKEM.Security.Live.Wide.Select

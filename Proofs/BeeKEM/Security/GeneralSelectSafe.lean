module

public import Proofs.BeeKEM.Security.GeneralAddressCurrent
public import Proofs.BeeKEM.Security.GeneralGateBoth
public import Proofs.BeeKEM.Security.SelectBook
public import Proofs.BeeKEM.Security.SelectProject

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {m n q h k r c : Nat} {M : Mask m q}
  {g : DAG} {qs : List (Query (User m))}

def Mask.Safe (M : Mask m q) (g : DAG) (qs : List (Query (User m))) (k c : Nat) : Prop :=
  (∀ x, M.initial x = true → Archive.InitialGone qs k c x) ∧
  ∀ i, M.row i = true → Archive.RotationGone g qs k c (i.val+1)

namespace Mask.Safe

theorem gone (ok : M.Safe g qs k c) {dst : Address m q h} (marked : M.mark dst = true) :
    Origin.Gone g qs k c dst := by
  rcases dst with x | ⟨i,l⟩ | ⟨i,l⟩
  · exact ok.1 x marked
  · trivial
  · exact .inr (ok.2 i marked)

theorem of_absent (init : ∀ x, M.initial x = true → ∀ s, Query.compromise x s ∉ qs)
    (rows : ∀ x s, Query.compromise x s ∈ qs → ∀ i, M.row i = true → i.val+1 ∉ s) :
    M.Safe g qs k c := by
  refine ⟨fun x hx ↦ .absent (init x hx), ?_⟩
  intro i marked x s leak seen _
  exact (rows x s leak i marked seen).elim

theorem of_seen (init : ∀ x, M.initial x = true → Archive.InitialGone qs k c x)
    (rows : ∀ x s, Query.compromise x s ∈ qs → ∀ i, M.row i = true → i.val+1 ∈ s →
      Query.update x (i.val+1) ∈ qs → i.val+1 ≤ c ∧ c ∈ s) :
    M.Safe g qs k c :=
  ⟨init, fun i marked x s leak hi rot ↦ .inl (rows x s leak i marked hi rot)⟩

theorem of_interval (init : ∀ x, M.initial x = true → Archive.InitialGone qs k c x)
    (rows : ∀ i, M.row i = true → r ≤ i.val ∧ i.val < c)
    (gap : Archive.OutsideOrLast g qs k r c) : M.Safe g qs k c :=
  ⟨init, fun i marked ↦ gap.gone (Nat.lt_succ_of_le (rows i marked).1) (rows i marked).2⟩

theorem of_round (init : ∀ x, M.initial x = true → Archive.InitialGone qs k c x)
    (rows : ∀ i, M.row i = true → r ≤ i.val ∧ i.val < c)
    (round : Archive.FinalRound g qs r c) : M.Safe g qs k c :=
  of_interval init rows round.outside_or_last

theorem of_window (rows : ∀ i, M.row i = true → i.val < c)
    (window : Archive.Window qs k c) : M.Safe g qs k c :=
  of_interval (fun x _ ↦ window.initial x) (fun i hi ↦ ⟨Nat.zero_le _, rows i hi⟩)
    (window.outside 0).outside_or_last

end Mask.Safe

variable {a : User m} {ctr : Nat} (M : Mask m q) (hh : 0 < h) (K : Keys P)
  (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
  (k : Nat) (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool)
  (B : Player P n m) (i : Slot q)

local notation "D" => generate m q h hh K e
local notation "A" => Data.adapt D f k x w B
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w (x,y)

theorem listed_of_safe (queries : Game.QueryBound B (q+1))
    (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr (i.val+1) ∈ (run).log)
    (up : IsUpdate (run).log (i.val+1))
    (ok : M.Safe (run).dag (run).log k (i.val+1)) :
    Screen.Listed (known (book M x)) (Archive.snapshots D k (x,y) w A) := by
  intro u z answer p hp
  obtain ⟨dst, free, same⟩ :=
    Origin.held_off_gone hh K e f k (x,y) w B queries safe challenge up u z answer p hp
  exact recognizes M x ⟨dst, Bool.eq_false_iff.mpr (fun marked ↦ free (ok.gone marked)), same⟩

end Proofs.BeeKEM.Security.Live.Wide.Select

module

public import Proofs.BeeKEM.Security.GeneralCutWindow
public import Proofs.BeeKEM.Security.LaterScope

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h ctr : Nat} {a : User m}
  (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (ω : Coins (Draw P m q h) (Bits n))
  (w : Nat → Bool) (A : Player P n m) (i : Slot q)

local notation "D" => generate m q h hh K e
local notation "B" => Data.adapt D f k (Prod.fst ω) w A
local notation "run" => Game.run (Source.game (Data.derived D f)) A k w ω

theorem held_after_window (queries : Game.QueryBound A (q+1))
    (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr (i.val+1) ∈ (run).log)
    (up : IsUpdate (run).log (i.val+1))
    (ok : Archive.Window (run).log k (i.val+1)) :
    ∀ x z, (x,z) ∈ Archive.snapshots D k ω w B → ∀ p ∈ z.held.map Prod.fst,
      ∃ j : Slot q, i < j ∧ table ω.1 (focus j ⟨0, hh⟩) = p := by
  rw [Data.adapt_run] at safe challenge up ok
  intro u z answer p hp
  obtain ⟨op, mem, lt, _, value⟩ := Archive.held_window D k ω w B safe challenge up ok answer hp
  have limit := (D).numbered.operation_le ((D).adapt_bound f k ω.1 w queries) k ω w op mem
  refine ⟨Repeated.slot q op, ?_, ?_⟩
  · rw [Fin.lt_def, Repeated.slot_val limit]
    omega
  · simpa only [generate, tape, dite_eq_left hh] using value.symm

namespace Later

def Windowed (A : Player P n m) (k : Nat) (x : Draw P m q h) : Prop :=
  ∀ (i : Slot q) y, let t := ((D).derived f).game.run A k (fun _ ↦ false) (x,y)
    Screen.Accept k i.val t → Archive.Window t.log k (i.val+1)

theorem windowed_of_timely (A : Player P n m) (k : Nat) (x : Draw P m q h)
    (ok : Timely hh K e f A k x) : Windowed hh K e f A k x :=
  fun i y score ↦ (ok i y score).window

theorem ready_of_window (A : Player P n m) (k : Nat) (x : Draw P m q h)
    (queries : Game.QueryBound A (q+1))
    (ok : Windowed hh K e f A k x) : Ready hh K e f A k x := by
  intro i y score u z observed p mem
  obtain ⟨a, c, challenge⟩ := score.2.1
  exact recognizes hh i (held_after_window hh K e f k (x,y) (fun _ ↦ false) A i queries
    score.1.1 challenge score.2.2 (ok i y score) u z observed p mem)

end Later
end Proofs.BeeKEM.Security.Live.Wide

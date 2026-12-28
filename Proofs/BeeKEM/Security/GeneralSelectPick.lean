module

public import Proofs.BeeKEM.Security.GeneralSelectConcurrent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

structure Menu (m q L : Nat) where
  mask : Slot q → Fin L → Mask m q
  active : ∀ i r, (mask i r).row i = true
  fallback : Fin L

abbrev Rule (m q : Nat) :=
  Slot q → Mask m q → DAG → List (Query (User m)) → Bool

namespace Menu

variable {m q L : Nat} (C : Menu m q L) (rule : Rule m q)

def pick (i : Slot q) (g : DAG) (qs : List (Query (User m))) : Fin L :=
  ((List.finRange L).find? fun r ↦ rule i (C.mask i r) g qs).getD C.fallback

def plan : Plan m q L where
  part i t := C.pick rule i t.dag t.log
  mask := C.mask
  active := C.active

theorem pick_good {i : Slot q} {g : DAG} {qs : List (Query (User m))}
    (found : ∃ r, rule i (C.mask i r) g qs = true) :
    rule i (C.mask i (C.pick rule i g qs)) g qs = true := by
  unfold pick
  cases eq : (List.finRange L).find? (fun r ↦ rule i (C.mask i r) g qs) with
  | none =>
    obtain ⟨r, hit⟩ := found
    exact (List.find?_eq_none.mp eq r (List.mem_finRange r) hit).elim
  | some r =>
    have hit := List.find?_some eq
    exact hit

theorem picked {k : Nat} {i : Slot q} {r : Fin L} {t : Transcript (User m)}
    (score : accept (C.plan rule).part k i r t)
    (found : ∃ j, rule i (C.mask i j) t.dag t.log = true) :
    rule i (C.mask i r) t.dag t.log = true := by
  rw [← score.2]
  exact C.pick_good rule found

theorem pick_iff {i : Slot q} {g : DAG} {qs : List (Query (User m))} :
    rule i (C.mask i (C.pick rule i g qs)) g qs = true ↔
      ∃ r, rule i (C.mask i r) g qs = true :=
  ⟨fun h ↦ ⟨_, h⟩, C.pick_good rule⟩

variable {P : Suite} {n h : Nat} (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (B : Player P n m) (k : Nat) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "run" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)
local notation "final" => Data.derivedFinal D f B k (fun _ ↦ false)

theorem ready_of_rule (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (sound : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      ∀ r, rule i (C.mask i r) (run (x,y)).dag (run (x,y)).log = true →
        (C.mask i r).Sources x (final (x,y)) ∧
          (C.mask i r).Timed (run (x,y)).dag (run (x,y)).log k (i.val+1))
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      ∃ r, rule i (C.mask i r) (run (x,y)).dag (run (x,y)).log = true) :
    Ready (C.plan rule) hh K e f B k x := by
  apply ready_of_timed _ hh K e f B k x limit room
  intro i r y score
  exact sound i y score.1 r (C.picked rule score (cover i y score.1))

theorem ready_of_log_rule (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (sound : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      ∀ r, rule i (C.mask i r) (run (x,y)).dag (run (x,y)).log = true →
        (C.mask i r).Past (run (x,y)).dag (run (x,y)).log ∧
          (C.mask i r).Timed (run (x,y)).dag (run (x,y)).log k (i.val+1))
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      ∃ r, rule i (C.mask i r) (run (x,y)).dag (run (x,y)).log = true) :
    Ready (C.plan rule) hh K e f B k x := by
  apply ready_of_timed_log _ hh K e f B k x limit room
  intro i r y score
  exact sound i y score.1 r (C.picked rule score (cover i y score.1))

end Menu
end Proofs.BeeKEM.Security.Live.Wide.Select

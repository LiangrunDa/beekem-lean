module

public import Proofs.BeeKEM.Security.GeneralRosterLeast
public import Proofs.BeeKEM.Security.GeneralRosterSources

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Menu

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h L k : Nat} {i : Slot q} {t : Transcript (User m)}
  (C : Menu m q L)

def byRoster (k : Nat) : Plan m q L := C.plan (Scan.rosterRule k)

def CoversRoster (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∃ r, (C.mask i r).Rostered t.dag t.log ∧ (C.mask i r).Timed t.dag t.log k (i.val+1)

theorem coversRoster_iff (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    C.CoversRoster k i t ↔
      Scan.rosterRule k i (C.mask i ((C.byRoster k).part i t)) t.dag t.log = true := by
  change _ ↔ Scan.rosterRule k i (C.mask i (C.pick (Scan.rosterRule k) i t.dag t.log))
    t.dag t.log = true
  rw [pick_iff]
  simp only [CoversRoster, Scan.rosterRule_iff]

theorem coversRoster_of_required (ok : C.CoversRequired k i t) : C.CoversRoster k i t := by
  obtain ⟨r, required, timed⟩ := ok
  exact ⟨r, required.rostered, timed⟩

theorem coveredRoster (ok : C.CoversRoster k i t) :
    let M := (C.byRoster k).mask i ((C.byRoster k).part i t)
    M.Rostered t.dag t.log ∧ M.Timed t.dag t.log k (i.val+1) :=
  Scan.rosterRule_iff.mp ((C.coversRoster_iff k i t).mp ok)

theorem visible_roster (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    (C.byRoster k).part i (Public.visible t) = (C.byRoster k).part i t := rfl

theorem coversRoster_of_least (included : ∃ r, C.mask i r = rosterLeast t.dag t.log i)
    (timed : (rosterLeast t.dag t.log i).Timed t.dag t.log k (i.val+1)) :
    C.CoversRoster k i t := by
  obtain ⟨r, eq⟩ := included
  refine ⟨r, ?_⟩
  rw [eq]
  exact ⟨rosterLeast_rostered _ _ _, timed⟩

theorem timed_of_roster (ok : C.CoversRoster k i t) :
    (rosterLeast t.dag t.log i).Timed t.dag t.log k (i.val+1) := by
  obtain ⟨r, required, timed⟩ := ok
  exact rosterLeast_timed required (C.active i r) timed

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (B : Player P n m) (k : Nat) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "run" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)

theorem ready_of_roster (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      C.CoversRoster k i (run (x,y))) :
    Ready (C.byRoster k) hh K e f B k x := by
  apply ready_of_roster_log _ hh K e f B k x limit room
  intro i r y score
  rw [← score.2]
  exact C.coveredRoster (cover i y score.1)

theorem ready_of_rosterLeast (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      let t := run (x,y)
      (∃ r, C.mask i r = rosterLeast t.dag t.log i) ∧
        (rosterLeast t.dag t.log i).Timed t.dag t.log k (i.val+1)) :
    Ready (C.byRoster k) hh K e f B k x := by
  apply C.ready_of_roster hh K e f B k x limit room
  intro i y score
  obtain ⟨found, timed⟩ := cover i y score
  exact C.coversRoster_of_least found timed

end Proofs.BeeKEM.Security.Live.Wide.Select.Menu

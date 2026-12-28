module

public import Proofs.BeeKEM.Security.GeneralSelectJudge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Menu

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h L : Nat} (C : Menu m q L)

def byLog (k : Nat) : Plan m q L := C.plan (Scan.rule k)

def Covers (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∃ r, (C.mask i r).Past t.dag t.log ∧ (C.mask i r).Timed t.dag t.log k (i.val+1)

theorem covers_iff (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    C.Covers k i t ↔ Scan.rule k i (C.mask i ((C.byLog k).part i t)) t.dag t.log = true := by
  change _ ↔ Scan.rule k i (C.mask i (C.pick (Scan.rule k) i t.dag t.log)) t.dag t.log = true
  rw [pick_iff]
  simp only [Covers, Scan.rule_iff]

theorem covered {k : Nat} {i : Slot q} {t : Transcript (User m)} (existsMask : C.Covers k i t) :
    let M := (C.byLog k).mask i ((C.byLog k).part i t)
    M.Past t.dag t.log ∧ M.Timed t.dag t.log k (i.val+1) :=
  Scan.rule_iff.mp ((C.covers_iff k i t).mp existsMask)

theorem visible (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    (C.byLog k).part i (Public.visible t) = (C.byLog k).part i t := rfl

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (B : Player P n m) (k : Nat) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "run" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)

theorem ready_of_log (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      C.Covers k i (run (x,y))) :
    Ready (C.byLog k) hh K e f B k x := by
  apply ready_of_timed_log _ hh K e f B k x limit room
  intro i r y score
  rw [← score.2]
  exact C.covered (cover i y score.1)

theorem ready_of_safe (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      ∃ r, (C.mask i r).Past (run (x,y)).dag (run (x,y)).log ∧
        (C.mask i r).Safe (run (x,y)).dag (run (x,y)).log k (i.val+1)) :
    Ready (C.byLog k) hh K e f B k x := by
  apply C.ready_of_log hh K e f B k x limit room
  intro i y score
  obtain ⟨r, past, safe⟩ := cover i y score
  exact ⟨r, past, safe.timed⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Menu

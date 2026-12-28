module

public import Proofs.BeeKEM.Security.GeneralSelectRequiredViews

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h L k c : Nat} {M : Mask m q} {g : DAG}
  {qs : List (Query (User m))} {i : Slot q}

theorem least_timed (required : M.Required g qs) (active : M.row i = true)
    (timed : M.Timed g qs k c) : (least g qs i).Timed g qs k c := by
  obtain ⟨initial, row⟩ := least_subset required active
  exact ⟨fun b hb ↦ timed.1 b (initial b hb), fun j hj ↦ timed.2 j (row j hj)⟩

theorem least_timed_iff : (least g qs i).Timed g qs k c ↔
    ∃ M : Mask m q, M.row i = true ∧ M.Required g qs ∧ M.Timed g qs k c :=
  ⟨fun ok ↦ ⟨_, least_active .., least_required _ _ _, ok⟩,
    fun ⟨_, active, required, timed⟩ ↦ least_timed required active timed⟩

namespace Menu

variable (C : Menu m q L)

def byRequired (k : Nat) : Plan m q L := C.plan (Scan.requiredRule k)

def CoversRequired (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∃ r, (C.mask i r).Required t.dag t.log ∧ (C.mask i r).Timed t.dag t.log k (i.val+1)

theorem coversRequired_iff (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    C.CoversRequired k i t ↔
      Scan.requiredRule k i (C.mask i ((C.byRequired k).part i t)) t.dag t.log = true := by
  change _ ↔ Scan.requiredRule k i (C.mask i (C.pick (Scan.requiredRule k) i t.dag t.log))
    t.dag t.log = true
  rw [pick_iff]
  simp only [CoversRequired, Scan.requiredRule_iff]

theorem coversRequired_of_latest {t : Transcript (User m)}
    (ok : C.CoversLatest k i t) : C.CoversRequired k i t := by
  obtain ⟨r, past, timed⟩ := ok
  exact ⟨r, past.required, timed⟩

theorem coveredRequired {t : Transcript (User m)} (existsMask : C.CoversRequired k i t) :
    let M := (C.byRequired k).mask i ((C.byRequired k).part i t)
    M.Required t.dag t.log ∧ M.Timed t.dag t.log k (i.val+1) :=
  Scan.requiredRule_iff.mp ((C.coversRequired_iff k i t).mp existsMask)

theorem visible_required (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    (C.byRequired k).part i (Public.visible t) = (C.byRequired k).part i t := rfl

theorem coversRequired_of_least {t : Transcript (User m)}
    (included : ∃ r, C.mask i r = least t.dag t.log i)
    (timed : (least t.dag t.log i).Timed t.dag t.log k (i.val+1)) :
    C.CoversRequired k i t := by
  obtain ⟨r, eq⟩ := included
  refine ⟨r, ?_⟩
  rw [eq]
  exact ⟨least_required _ _ _, timed⟩

theorem timed_of_required {t : Transcript (User m)} (existsMask : C.CoversRequired k i t) :
    (least t.dag t.log i).Timed t.dag t.log k (i.val+1) := by
  obtain ⟨r, required, timed⟩ := existsMask
  exact least_timed required (C.active i r) timed

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (B : Player P n m) (k : Nat) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "run" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)

theorem ready_of_required (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      C.CoversRequired k i (run (x,y))) :
    Ready (C.byRequired k) hh K e f B k x := by
  apply ready_of_required_log _ hh K e f B k x limit room
  intro i r y score
  rw [← score.2]
  exact C.coveredRequired (cover i y score.1)

theorem ready_of_least (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      let t := run (x,y)
      (∃ r, C.mask i r = least t.dag t.log i) ∧
        (least t.dag t.log i).Timed t.dag t.log k (i.val+1)) :
    Ready (C.byRequired k) hh K e f B k x := by
  apply C.ready_of_required hh K e f B k x limit room
  intro i y score
  obtain ⟨found, timed⟩ := cover i y score
  exact C.coversRequired_of_least found timed

end Menu
end Proofs.BeeKEM.Security.Live.Wide.Select

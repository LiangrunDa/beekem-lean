module

public import Proofs.BeeKEM.Security.GeneralSelectLatestLog
public import Proofs.BeeKEM.Security.GeneralSelectAuto

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

namespace Scan

variable {m q k : Nat} {M : Mask m q} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {i : Nat}

def latestRow (M : Mask m q) (g : DAG) (qs : List (Query (User m))) (i : Nat) (x : User m) :
    Bool :=
  (updates qs).all fun p ↦ decide (p.1 = x → p.2 ∈ g.past i → latest g qs i x p.2 = true →
    M.row (Repeated.slot q p.2) = true)

theorem latestRow_iff : latestRow M g qs i x = true ↔
    ∀ e ∈ g.past i, Query.update x e ∈ qs → Archive.LastRotation g qs i x e →
      M.row (Repeated.slot q e) = true := by
  simp only [latestRow, List.all_eq_true, Prod.forall, mem_updates, decide_eq_true_eq, latest_iff]
  exact ⟨fun ok e he rot last ↦ ok x e rot rfl he last,
    fun ok _ e rot eq he last ↦ ok e he (eq ▸ rot) last⟩

def latestPast (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Bool :=
  (updates qs).all fun p ↦ decide (0 < p.2 → p.2 ≤ q+1 → M.row (Repeated.slot q p.2) = true →
    (List.finRange (m+1)).all (fun b ↦ decide (b ≠ p.1 →
      (M.initial b = true ∨ refreshed qs (g.past p.2) b = true) ∧
      latestRow M g qs p.2 b = true)) = true)

theorem latestPast_iff : latestPast M g qs = true ↔ M.LatestPast g qs := by
  simp only [latestPast, List.all_eq_true, Prod.forall, mem_updates, decide_eq_true_eq,
    List.mem_finRange, true_implies, refreshed_iff, latestRow_iff]
  exact ⟨fun ok i pos le a up mark ↦ ok a i up pos le mark,
    fun ok a i up pos le mark ↦ ok i pos le a up mark⟩

def latestRule (k : Nat) : Rule m q :=
  fun i M g qs ↦ latestPast M g qs && timed M g qs k (i.val+1)

theorem latestRule_iff {e : Slot q} :
    latestRule k e M g qs = true ↔ M.LatestPast g qs ∧ M.Timed g qs k (e.val+1) := by
  rw [latestRule, Bool.and_eq_true, latestPast_iff, timed_iff]

end Scan

namespace Menu

variable {P : Suite} {n m q h L : Nat} (C : Menu m q L)

def byLatest (k : Nat) : Plan m q L := C.plan (Scan.latestRule k)

def CoversLatest (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∃ r, (C.mask i r).LatestPast t.dag t.log ∧ (C.mask i r).Timed t.dag t.log k (i.val+1)

theorem coversLatest_iff (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    C.CoversLatest k i t ↔
      Scan.latestRule k i (C.mask i ((C.byLatest k).part i t)) t.dag t.log = true := by
  change _ ↔ Scan.latestRule k i (C.mask i (C.pick (Scan.latestRule k) i t.dag t.log))
    t.dag t.log = true
  rw [pick_iff]
  simp only [CoversLatest, Scan.latestRule_iff]

theorem coversLatest_of_log {k : Nat} {i : Slot q} {t : Transcript (User m)}
    (ok : C.Covers k i t) : C.CoversLatest k i t := by
  obtain ⟨r, past, timed⟩ := ok
  exact ⟨r, past.latest, timed⟩

theorem coveredLatest {k : Nat} {i : Slot q} {t : Transcript (User m)}
    (existsMask : C.CoversLatest k i t) :
    let M := (C.byLatest k).mask i ((C.byLatest k).part i t)
    M.LatestPast t.dag t.log ∧ M.Timed t.dag t.log k (i.val+1) :=
  Scan.latestRule_iff.mp ((C.coversLatest_iff k i t).mp existsMask)

theorem visible_latest (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    (C.byLatest k).part i (Public.visible t) = (C.byLatest k).part i t := rfl

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (B : Player P n m) (k : Nat) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "run" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)

theorem ready_of_latest (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      C.CoversLatest k i (run (x,y))) :
    Ready (C.byLatest k) hh K e f B k x := by
  apply ready_of_latest_log _ hh K e f B k x limit room
  intro i r y score
  rw [← score.2]
  exact C.coveredLatest (cover i y score.1)

end Menu
end Proofs.BeeKEM.Security.Live.Wide.Select

module

public import Proofs.BeeKEM.Security.GeneralWalletReady

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Menu

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h L k : Nat} {i : Slot q} {t : Transcript (User m)}
  (C : Menu m q L)

def byWallet (k : Nat) : Plan m q L := C.plan (Scan.walletRule k)

def CoversWallet (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∃ r, (C.mask i r).Rostered t.dag t.log ∧ (C.mask i r).OutsideWallet t.log k

theorem coversWallet_iff (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    C.CoversWallet k i t ↔
      Scan.walletRule k i (C.mask i ((C.byWallet k).part i t)) t.dag t.log = true := by
  change _ ↔ Scan.walletRule k i (C.mask i (C.pick (Scan.walletRule k) i t.dag t.log))
    t.dag t.log = true
  rw [pick_iff]
  simp only [CoversWallet, Scan.walletRule_iff]

theorem coversWallet_of_roster (ok : C.CoversRoster k i t)
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (asked : Timing.Asked t.log (i.val+1)) (update : IsUpdate t.log (i.val+1)) :
    C.CoversWallet k i t := by
  obtain ⟨r, required, timed⟩ := ok
  exact ⟨r, required, timed.outsideWallet log safe asked update⟩

theorem coveredWallet (ok : C.CoversWallet k i t) :
    let M := (C.byWallet k).mask i ((C.byWallet k).part i t)
    M.Rostered t.dag t.log ∧ M.OutsideWallet t.log k :=
  Scan.walletRule_iff.mp ((C.coversWallet_iff k i t).mp ok)

theorem visible_wallet (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    (C.byWallet k).part i (Public.visible t) = (C.byWallet k).part i t := rfl

theorem coversWallet_of_least (included : ∃ r, C.mask i r = rosterLeast t.dag t.log i)
    (ok : (rosterLeast t.dag t.log i).OutsideWallet t.log k) :
    C.CoversWallet k i t := by
  obtain ⟨r, eq⟩ := included
  refine ⟨r, ?_⟩
  rw [eq]
  exact ⟨rosterLeast_rostered _ _ _, ok⟩

theorem clear_of_wallet (ok : C.CoversWallet k i t) : Scan.walletClear t.dag t.log k i = true := by
  obtain ⟨r, chosen, free⟩ := ok
  exact Scan.walletClear_iff.mpr ⟨_, C.active i r, chosen, free⟩

theorem wallet_iff_clear (included : ∃ r, C.mask i r = rosterLeast t.dag t.log i) :
    C.CoversWallet k i t ↔ Scan.walletClear t.dag t.log k i = true :=
  ⟨C.clear_of_wallet, fun h ↦ C.coversWallet_of_least included (Scan.outsideWallet_iff.mp h)⟩

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (B : Player P n m) (k : Nat) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "run" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)

theorem ready_of_wallet (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      C.CoversWallet k i (run (x,y))) :
    Ready (C.byWallet k) hh K e f B k x := by
  apply ready_of_wallet_log _ hh K e f B k x limit room
  intro i r y score
  rw [← score.2]
  exact C.coveredWallet (cover i y score.1)

theorem ready_of_walletClear (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      let t := run (x,y)
      (∃ r, C.mask i r = rosterLeast t.dag t.log i) ∧
        Scan.walletClear t.dag t.log k i = true) :
    Ready (C.byWallet k) hh K e f B k x := by
  apply C.ready_of_wallet hh K e f B k x limit room
  intro i y score
  obtain ⟨found, clear⟩ := cover i y score
  exact (C.wallet_iff_clear found).mpr clear

theorem ready_wallet_of_roster (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      C.CoversRoster k i (run (x,y))) :
    Ready (C.byWallet k) hh K e f B k x := by
  apply C.ready_of_wallet hh K e f B k x limit room
  intro i y score
  exact C.coversWallet_of_roster (cover i y score)
    (Timing.actual_derived (D) k (x,y) _ B f) score.1.1 score.2.1 score.2.2

end Proofs.BeeKEM.Security.Live.Wide.Select.Menu

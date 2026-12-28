module

public import Proofs.BeeKEM.Security.GeneralWalletCritical

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge Timing

variable {P : Suite} {m n q h L k : Nat} {i : Slot q} {t : Transcript (User m)}
  {g : DAG} {qs : List (Query (User m))} {M : Mask m q}

def Scan.criticalRule : Rule m q := fun i M g qs ↦ walletRule (critical g qs) i M g qs

theorem Scan.criticalRule_iff :
    criticalRule i M g qs = true ↔ M.Rostered g qs ∧ M.OutsideWallet qs (critical g qs) :=
  walletRule_iff

namespace Menu

variable (C : Menu m q L)

def byCritical : Plan m q L := C.plan Scan.criticalRule

def CoversCritical (i : Slot q) (t : Transcript (User m)) : Prop :=
  C.CoversWallet (Scan.critical t.dag t.log) i t

theorem coversCritical_iff (i : Slot q) (t : Transcript (User m)) :
    C.CoversCritical i t ↔ Scan.criticalRule i (C.mask i (C.byCritical.part i t)) t.dag t.log = true := by
  change _ ↔ Scan.criticalRule i (C.mask i (C.pick Scan.criticalRule i t.dag t.log))
    t.dag t.log = true
  rw [pick_iff]
  simp only [CoversCritical, CoversWallet, Scan.criticalRule_iff]

theorem critical_uniform (ok : C.CoversCritical i t) :
    let M := C.mask i (C.byCritical.part i t)
    M.Rostered t.dag t.log ∧ M.UniformWallet t.dag t.log := by
  obtain ⟨chosen, free⟩ := Scan.criticalRule_iff.mp ((C.coversCritical_iff i t).mp ok)
  exact ⟨chosen, Scan.critical_uniform free⟩

theorem critical_iff_all (log : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log) :
    C.CoversCritical i t ↔ ∀ r, BeePred t.dag r t.log → C.CoversWallet r i t := by
  constructor
  · intro ok r good
    obtain ⟨chosen, free⟩ := C.critical_uniform ok
    exact ⟨_, chosen, free r good⟩
  · exact fun all ↦ all _ (Scan.critical_safe log safe)

theorem fixed_iff_all (log : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log) :
    (∃ j, (C.mask i j).Rostered t.dag t.log ∧ (C.mask i j).UniformWallet t.dag t.log) ↔
      ∀ r, BeePred t.dag r t.log → C.CoversWallet r i t := by
  constructor
  · rintro ⟨j, chosen, ok⟩ r good
    exact ⟨j, chosen, ok _ good⟩
  · intro all
    exact ⟨_, C.critical_uniform ((C.critical_iff_all log safe).mpr all)⟩

theorem coversCritical_of_uniform (log : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (included : ∃ j, C.mask i j = rosterLeast t.dag t.log i)
    (ok : Scan.uniformClear t.dag t.log i = true) : C.CoversCritical i t := by
  obtain ⟨j, eq⟩ := included
  refine ⟨j, ?_⟩
  rw [eq]
  have uniform := Scan.uniformWallet_iff.mp ok
  refine ⟨rosterLeast_rostered _ _ _, ?_⟩
  exact uniform _ (Scan.critical_safe log safe)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (B : Player P n m) (k : Nat) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "run" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)

theorem ready_of_critical (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      C.CoversCritical i (run (x,y))) :
    Ready C.byCritical hh K e f B k x := by
  apply ready_of_wallet_log _ hh K e f B k x limit room
  intro i r y score
  rw [← score.2]
  obtain ⟨chosen, free⟩ := C.critical_uniform (cover i y score.1)
  exact ⟨chosen, free k score.1.1.1⟩

theorem ready_of_uniformClear (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      let t := run (x,y)
      (∃ r, C.mask i r = rosterLeast t.dag t.log i) ∧
        Scan.uniformClear t.dag t.log i = true) :
    Ready C.byCritical hh K e f B k x := by
  apply C.ready_of_critical hh K e f B k x limit room
  intro i y score
  obtain ⟨found, clear⟩ := cover i y score
  exact C.coversCritical_of_uniform (entries_derived (D) k (x,y) _ B f) score.1.1 found clear

end Menu
end Proofs.BeeKEM.Security.Live.Wide.Select

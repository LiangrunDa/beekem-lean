module

public import Proofs.BeeKEM.Security.SelectLevelsNamesSame

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {f g : Equiv.Perm (User m)} {t r s : Transcript (User m)}
    {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

theorem positive (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (mem : j ∈ t.dag.atEvent (i.val+1)) : 0 < j := by
  obtain ⟨_,v,log,issued⟩ := Cone.aligned run up
  exact log.positive j (v.net.dag.event_subset v.closed issued (log.graph.symm ▸ mem))

theorem before (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (mem : j ∈ t.dag.atEvent (i.val+1)) : (t.dag.past j).card ≤ q := by
  have le : j ≤ q+1 := (Cone.le_event mem).trans i.isLt
  have sub : t.dag.past j ⊆ Ico 1 (q+1) :=
    fun a ha ↦ mem_Ico.mpr ⟨positive run up (t.dag.event_closed _ _ mem ha),
      (t.dag.ranked ha).trans_le le⟩
  simpa only [Nat.card_Ico,Nat.add_sub_cancel] using card_le_card sub

theorem height (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (mem : j ∈ t.dag.atEvent (i.val+1)) (N : Network (User m) P) :
    (N.materialize (t.dag.past j)).depth < h := by
  have room : Nat.clog 2 (q+2) < h := by
    cases run with
    | mk _ _ _ _ _ _ _ _ deep _ => exact deep
  have fit : Fits (N.materialize (t.dag.past j)) q :=
    (materialize_fits N _).mono ((card_filter_le _ _).trans (before run up mem))
  rw [fit.height]
  exact (Nat.clog_mono_right 2 (Nat.succ_le_succ fit.used)).trans_lt room

open HeaderLog

def addr (q h : Nat) (f : Equiv.Perm (User m)) : Equiv.Perm (Address m q h) :=
  Equiv.sumCongr f (Equiv.refl _)

theorem strip_plan {d : Tree (User m) (Header.labels (Address m q h))}
    (ok : d.Perfect) (small : d.depth < h) (u : User m) (a : Slot q) :
    d.plan (Header.keys _) u (HeaderLog.strip (addr q h f) a) =
      d.plan (Header.keys _) u (HeaderLog.strip id a) := by
  apply plan_eq ok
  · intro l le
    simp only [HeaderLog.strip,dite_eq_left (le.trans_lt small)]
    rfl
  · intro l lt
    simp only [HeaderLog.strip,Nat.add_sub_cancel,dite_eq_left (lt.trans small)]
    rfl
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

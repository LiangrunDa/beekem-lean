module

public import Proofs.BeeKEM.Security.PhaseTrafficClockGroups

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {H : Sketch m} {lo hi : Nat}

theorem source_same (same : w.dag = t.dag) (log : List.Forall₂ Weakens t.log w.log) :
    localSource q t d x = localSource q w d x := by
  simp only [localSource,same,Phase.source log]
  have eq (a : Wide.Slot q) : ordinal t.log x a = ordinal w.log x a :=
    congrArg Prod.snd (key_stable log : key t.log x a = key w.log x a)
  simp only [eq]

theorem update_same (log : List.Forall₂ Weakens qs ys) :
    Query.update x e ∈ qs ↔ Query.update x e ∈ ys := by
  rw [← Scan.mem_updates,← Scan.mem_updates,Phase.updates log]

theorem path_same (same : w.dag = t.dag) (log : List.Forall₂ Weakens t.log w.log)
    (path : RosterDepends w.dag w.log i j) : RosterDepends t.dag t.log i j := by
  rw [same] at path
  have valid := (Phase.rostered_iff log _ _).mp (rosterLeast_rostered t.dag t.log i)
  exact rosterLeast_row.mp (valid.row (rosterLeast_active _ _ _) path)

theorem Follows.projected (h : Follows H t i) (same : w.dag = t.dag)
    (log : List.Forall₂ Weakens t.log w.log) : Follows H w i := by
  intro x touch j dep y up z other
  rw [← source_same same log,← key_stable log,← key_stable log]
  exact h x ((update_same log).mpr touch) j (path_same same log dep) y
    ((update_same log).mpr up) z other

theorem alone (hit : Captures lo hi 0 k [] t w) (short : hi-lo ≤ 1) : Alone q w := by
  intro i j p r
  rw [hit.2.1] at p r
  exact ((Phase.target_iff ..).mpr p).unique short ((Phase.target_iff ..).mpr r)

def Covers (H : Fin (r+2) → Sketch m) (q k : Nat) (t : Trace m) : Prop :=
  Game.Accept k true t → ∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
    (rosterLeast t.dag t.log i).OutsideWallet t.log k → ∃ a, Follows (H a) t i

theorem Fits.covers (ok : Fits H q t) : Covers (r := r) (fun _ ↦ H) q k t :=
  fun _ i hit _ ↦ ⟨0,ok i hit⟩

theorem Covers.projected {D : Fin (r+2) → Sketch m}
    (ok : Covers D q k t) (hit : Captures lo hi 0 k [] t w) (short : hi-lo ≤ 1)
    (win : Game.Accept k true w) (possible : Filtered.possible q k w = true) :
    ∃ a, Fits (D a) q w := by
  by_cases seen : ∃ i : Wide.Slot q, Targets (Common.all m) w.log i
  · obtain ⟨i,target⟩ := seen
    have point : Phase.target lo hi (Common.all m) t.log i := by
      rw [Phase.target_iff,window,← hit.2.1]
      exact target
    have log : List.Forall₂ Weakens t.log w.log := by
      rw [hit.2.1]
      exact window_weakens _ _ _
    have wallet : (Common.least q (Common.all m) w).OutsideWallet w.log k :=
      Scan.outsideWallet_iff.mp possible
    rw [ScanRows.Intervals.same_least hit short point] at wallet
    obtain ⟨a,h⟩ := ok (hit.score.mp win) i point.original
      ((Phase.outsideWallet_iff log _ _).mpr wallet)
    refine ⟨a,?_⟩
    intro j other
    rw [alone hit short j i other target]
    exact h.projected hit.1 log
  exact ⟨0,fun j target ↦ (seen ⟨j,target⟩).elim⟩

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows

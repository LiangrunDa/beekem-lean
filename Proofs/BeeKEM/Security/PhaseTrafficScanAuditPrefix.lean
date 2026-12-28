module

public import Proofs.BeeKEM.Security.PhaseTrafficScanAudit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows.Audit

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Online Serial throughRow)
open Pack.Labeling (Palette)
open Learning.BatchFit.Prune
open Learning.Joint.Meter.Color
open Pack.Meter (Routine)
open Cost (Tick ViewBound)
open Learning (Replayed)
open Agreement (StableLog)

open List

variable {m q L W k j : Nat} {F : Feature m q W} {D : Online m q L} {i : Fin L}
    {v t : Transcript (User m)}

theorem same_row (sub : v.log <+: t.log) {s : Wide.Slot q}
    (up : IsUpdate v.log (s.val+1)) :
    ((D.planWith F.cut).selected i v).row s = ((D.planWith F.cut).selected i t).row s := by
  obtain ⟨tail,part⟩ := sub
  obtain ⟨a,pub⟩ := up
  change D.read i s (F.cut s v.log) = D.read i s (F.cut s t.log)
  unfold Feature.cut
  rw [← part,Learning.Journey.cut_before tail ⟨_,pub,rfl⟩]

theorem least_mono (first : Replayed v) (last : Replayed t) (sub : v.log <+: t.log) :
    Neighborhood.Sub (Common.least q (Common.all m) v) (Common.least q (Common.all m) t) := by
  constructor
  · intro x mem
    obtain ⟨u,hit,need⟩ := Common.least_initial.mp mem
    refine Common.least_initial.mpr ⟨u,target_later sub hit,?_⟩
    rw [← rosterLeast_initial,← prefix_least first last sub hit.2]
    exact rosterLeast_initial.mpr need
  · intro s mem
    obtain ⟨u,hit,need⟩ := Common.least_row.mp mem
    refine Common.least_row.mpr ⟨u,target_later sub hit,?_⟩
    rw [← rosterLeast_row,← prefix_least first last sub hit.2]
    exact rosterLeast_row.mpr need

theorem earlier (first : Replayed v) (last : Replayed t)
    (sub : StableLog v.dag t.dag v.log t.log) (le : j ≤ k) (ok : Between F k D i t) :
    Between F j D i v := by
  obtain ⟨initial,rows⟩ := least_mono (q := q) first last sub.prefix
  refine ⟨fun x h ↦ ok.initial x (initial x h),?_,?_⟩
  · intro s h
    rw [same_row sub.prefix (Bands.Mirror.active_least s h)]
    exact ok.row s (rows s h)
  · have safe := sub.wallet le ok.wallet
    intro x w leak
    refine ⟨(safe x w leak).1,?_⟩
    intro s enabled seen up
    rw [same_row sub.prefix (show IsUpdate v.log (s.val+1) from ⟨x,up⟩)] at enabled
    exact (safe x w leak).2 s enabled seen up

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows.Audit

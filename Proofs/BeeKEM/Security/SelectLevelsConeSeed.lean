module

public import Proofs.BeeKEM.Security.SelectLevelsConeRoute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {t r : Transcript (User m)} {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

open TracePlan
open Replay.Mixed (Seed encode)

def seed (hh : 0 < h) (i : Slot q) (s : Stamp m) : Seed m q h :=
  let t := Stamp.trace s (i.val+1)
  let M := required hh i t
  (M.initial,fun j ↦ ⟨M.keep j,Nat.lt_succ_of_le (required_cap hh i t j)⟩)

theorem encode_seed (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1)) :
    encode i (seed hh i (stamp (i.val+1) t)) = required hh i t := by
  have eq := reconstruct run up
  have row (j : Slot q) :
      (encode i (seed hh i (stamp (i.val+1) t))).keep j = (required hh i t).keep j := by
    simp only [encode,seed,eq]
    split
    · rename_i same
      subst j
      exact (required_deep ..).symm
    split
    · rfl
    rename_i ne later
    symm
    by_contra bad
    have le := le_event (required_mem run up (Nat.pos_of_ne_zero bad))
    exact ne (le_antisymm (show j ≤ i from Nat.le_of_succ_le_succ le) (le_of_not_gt later))
  have start : (encode i (seed hh i (stamp (i.val+1) t))).initial =
      (required hh i t).initial := by simp only [encode,seed,eq]
  exact Contains.eq ⟨fun _ on ↦ by rwa [start],fun j ↦ (row j).ge⟩
    ⟨fun _ on ↦ by rwa [start] at on,fun j ↦ (row j).le⟩

theorem valid_seed_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (Evidence.byLog q h k t).Valid (encode i (seed hh i (stamp (i.val+1) t))) ↔
      CheckedOld hh k i t := by
  rw [encode_seed run hit.2.2,← run.checked hit,TracePlan.full_iff hh,TracePlan.valid_iff,
    and_iff_right (required_valid hh (run.ready hit)),and_iff_right (run.ready hit)]

theorem serves {p : Transcript (User m) → Prop} {s : Stamp m}
    (need : Density.Needed hh k i p t) (same : stamp (i.val+1) t = s) :
    (Evidence.byLog q h k t).Valid (encode i (seed hh i s)) := by
  subst s
  exact (valid_seed_iff need.2.1 need.2.2.1).mpr need.2.2.2.2

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone

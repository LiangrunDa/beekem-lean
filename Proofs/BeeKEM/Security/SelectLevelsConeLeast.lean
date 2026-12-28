module

public import Proofs.BeeKEM.Security.SelectLevelsConeRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {t r : Transcript (User m)} {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

open TracePlan

theorem feasible (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1)) :
    Feasible h i t := by
  cases run with
  | mk K e f x y w B limit room inj =>
    exact feasible_of_update hh K e f k i x y w B limit room inj up

theorem carry (first : Replay.RealLog q hh k t) (second : Replay.RealLog q hh k' r)
    (one : IsUpdate t.log (i.val+1)) (two : IsUpdate r.log (i.val+1))
    (same : stamp (i.val+1) t = stamp (i.val+1) r) :
    (Evidence.byLog q h 0 r).Valid (required hh i t) := by
  have valid := required_valid hh (feasible first one)
  obtain ⟨ini,row⟩ := (Evidence.wallet (z := HeaderLog.label (Evidence.separate m q h))).mp
    (Profile.outside_zero (required hh i t) r)
  refine ⟨ini,fun j ↦ ⟨row j,?_⟩⟩
  intro l ps found active
  have mem := required_mem first one (Nat.zero_lt_of_lt active)
  have copy : (Evidence.byLog q h 0 t).inputs j = (Evidence.byLog q h 0 r).inputs j :=
    inputs_eq (k := k) (k' := k') first second one two same mem
  rw [← copy] at found
  exact (valid.2 j).2 l ps found active

theorem required_eq (first : Replay.RealLog q hh k t) (second : Replay.RealLog q hh k' r)
    (one : IsUpdate t.log (i.val+1)) (two : IsUpdate r.log (i.val+1))
    (same : stamp (i.val+1) t = stamp (i.val+1) r) :
    required hh i t = required hh i r :=
  Contains.eq (TracePlan.least_required hh (carry first second one two same) (required_deep hh i t).ge)
    (TracePlan.least_required hh (carry second first two one same.symm) (required_deep hh i r).ge)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone

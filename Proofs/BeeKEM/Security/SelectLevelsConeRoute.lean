module

public import Proofs.BeeKEM.Security.SelectLevelsConeRead

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {t r : Transcript (User m)} {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

open TracePlan Links

variable {E F : Evidence m q h} {x y b : Address m q h}

theorem next_iff (copy : ∀ j, 0 < (extract E x).keep j → E.inputs j = F.inputs j)
    (path : TracePlan.Route E x y) : edge false E y b ↔ edge false F y b := by
  rcases y with _|_|⟨u,l⟩
  · simp [edge,demand]
  · simp [edge,demand]
  have mark : l.val < (extract E x).keep u :=
    of_decide_eq_true (TracePlan.marked (mem_closure.mpr path))
  simp only [edge,demand,copy u (Nat.zero_lt_of_lt mark)]

theorem close_eq (copy : ∀ j, 0 < (extract E x).keep j → E.inputs j = F.inputs j) :
    closure E x = closure F x := by
  ext b
  rw [mem_closure,mem_closure]
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | tail prev link ih => exact ih.tail ((next_iff copy prev).mp link)
  intro path
  induction path with
  | refl => exact .refl
  | tail _ link ih => exact ih.tail ((next_iff copy ih).mpr link)

theorem reconstruct (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1)) :
    required hh i (Stamp.trace (stamp (i.val+1) t) (i.val+1)) = required hh i t := by
  symm
  unfold required extract
  apply congrArg TracePlan.pack
  exact close_eq fun _ high ↦ (read run up (required_mem run up high)).symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone

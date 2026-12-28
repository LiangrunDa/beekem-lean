module

public import Proofs.BeeKEM.Security.SelectLevelsExpansionDistance

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

open Replay.Nearby (Near pending)
open Replay.Mixed (Seed)

namespace References

variable (C : References m q) (R : Nat → Nat) (d : Target.Selectors m q)

def empty (m q : Nat → Nat) : References m q where
  width _ := 0
  poly := PolyBound.const 0
  table _ _ := Fin.elim0

def stages : Nat → References m q
  | 0 => empty m q
  | _+1 => C

def radii : Expansion m q R where
  refs := C.stages
  radius n := ⟨fun z _ ↦ min (n-1) (R z),fun _ _ ↦ min_le_right ..⟩
  bound := C.width
  poly := C.poly
  fits n z := by cases n <;> simp [stages,empty]
  grow n z k i t := by
    cases n with
    | zero =>
      rintro ⟨a,_⟩
      exact Fin.elim0 (show Fin 0 from a)
    | succ n =>
      intro ok
      exact ok.mono (min_le_min_right _ (Nat.sub_le_sub_right (Nat.le_succ _) _))

def distance (r : Nat) : PublicEvent m := fun z k ↦
  Replay.Nearby.AtDistance (C.table z k) k r (d z).2.2.1

theorem empty_none (z k : Nat) (i : Slot (q z)) (t : Transcript (User (m z))) :
    ¬ Near ((empty m q).table z k) k 0 i t := by
  rintro ⟨a,_⟩
  exact Fin.elim0 (show Fin 0 from a)

theorem radii_layer (n z k : Nat) (le : n ≤ R z) :
    (C.radii R).layer d n z k = C.distance d n z k := by
  funext t
  apply propext
  rw [Expansion.layer_iff]
  cases n with
  | zero =>
    simp only [radii,stages,Nat.zero_sub,Nat.sub_self,Nat.zero_min,empty_none,not_false_eq_true,
      true_and,distance,Replay.Nearby.distance_zero]
  | succ n =>
    simp only [radii,stages,Nat.add_sub_cancel,min_eq_left le,min_eq_left (Nat.le_of_succ_le le),
      distance,Replay.Nearby.distance_succ]

end References

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

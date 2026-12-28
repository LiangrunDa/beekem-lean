module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet

open Cost (Tick)

variable {m q L p d : Nat}

def Compatible (log : List (Field m q)) (M : Mask m q) :=
  ∀ a ∈ log, a.allowed M = true

def repairMask (log : List (Field m q)) (M : Mask m q) : Mask m q where
  initial a := if .registered a ∈ log then true
    else if .localKey a ∈ log then false else M.initial a
  row j := if .epoch j ∈ log then false else M.row j

theorem Compatible.repaired {log : List (Field m q)} {N : Mask m q}
    (ok : Compatible log N) (M : Mask m q) : Compatible log (repairMask log M) := by
  intro a mem
  cases a with
  | registered u => simp [Field.allowed,repairMask,mem]
  | localKey u =>
    have localOff : N.initial u = false := by simpa [Field.allowed] using ok _ mem
    have absent : Field.registered u ∉ log := fun h ↦ Bool.false_ne_true
      (localOff.symm.trans (ok _ h))
    simp [Field.allowed,repairMask,mem,absent]
  | epoch j => simp [Field.allowed,repairMask,mem]
  | dummy => rfl

theorem Compatible.unchanged {log : List (Field m q)} {M : Mask m q}
    (ok : Compatible log M) : repairMask log M = M := by
  refine congrArg₂ Mask.mk (funext fun a ↦ ?_) (funext fun j ↦ ?_)
  · split
    next mem => exact (ok _ mem).symm
    next =>
      split
      next mem => symm; simpa [Field.allowed] using ok _ mem
      next => rfl
  · split
    next mem => symm; simpa [Field.allowed] using ok _ mem
    next => rfl

def seen (d : Nat) (log : List (Field m q)) (a : Field m q) : Tick Bool :=
  let hit := Cost.someOf (log.take d) fun b ↦ ⟨decide (a = b),4⟩
  ⟨hit.value,hit.steps + 3*d + 1⟩

theorem seen_value {log : List (Field m q)} (short : log.length ≤ d) (a : Field m q) :
    (seen d log a).value = true ↔ a ∈ log := by
  simp [seen, List.take_of_length_le short]

def searchPrice (d : Nat) := Cost.scanBound d 4 + 3*d + 1

theorem seen_steps (d : Nat) (log : List (Field m q)) (a : Field m q) :
    (seen d log a).steps ≤ searchPrice d :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (Cost.someOf_steps (f := fun b ↦ ⟨decide (a = b),4⟩)
      (List.length_take_le d log) (fun _ _ ↦ le_rfl)) (3*d)) 1

namespace Builder

variable (B : Builder m q L)

def repair (d : Nat) (log : List (Field m q)) : Builder m q L where
  fallback := B.fallback
  initial r a :=
    let registered := seen d log (.registered a)
    let secret := seen d log (.localKey a)
    let prior := B.initial r a
    ⟨if registered.value then true else if secret.value then false else prior.value,
      prior.steps + registered.steps + secret.steps + 5⟩
  row r j :=
    let epoch := seen d log (.epoch j)
    let prior := B.row r j
    ⟨if epoch.value then false else prior.value,prior.steps + epoch.steps + 3⟩
  ask := B.ask

theorem repair_mask {log : List (Field m q)} (short : log.length ≤ d) (r : Fin L) :
    ((B.repair d log).menu.mask r) = repairMask log (B.menu.mask r) := by
  simp only [menu,repair,seen_value short,repairMask]

theorem repair_access (d : Nat) (log : List (Field m q)) :
    (B.repair d log).access = B.access := rfl

def repairCost (d p : Nat) := p + searchPrice d + searchPrice d + 5

theorem repair_steps (d : Nat) (log : List (Field m q)) (cheap : B.Within p) :
    (B.repair d log).Within (repairCost d p) := by
  have le : p ≤ repairCost d p := by unfold repairCost; omega
  refine ⟨cheap.fallback.trans le, ?_, ?_, fun a c ↦ (cheap.ask a c).trans le⟩
  · intro r a
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (cheap.initial r a)
      (seen_steps d log _)) (seen_steps d log _)) 5
  · intro r j
    exact Nat.add_le_add ((Nat.add_le_add (cheap.row r j) (seen_steps d log _)).trans
      (Nat.le_add_right _ _)) (by decide : 3 ≤ 5)

theorem repair_poly {d p : Nat → Nat} (pd : PolyBound d) (pp : PolyBound p) :
    PolyBound (fun z ↦ repairCost (d z) (p z)) :=
  let once := ((Cost.scan_poly pd (PolyBound.const 4)).add
    ((PolyBound.const 3).mul pd)).add (PolyBound.const 1)
  ((pp.add once).add once).add (PolyBound.const 5)

end Builder

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet

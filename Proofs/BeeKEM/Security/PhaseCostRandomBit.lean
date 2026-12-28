module

public import Proofs.BeeKEM.Security.PhaseCostByKeyFamily
public import Proofs.BeeKEM.Security.PhaseByKeyAudit
public import Proofs.BeeKEM.Security.PhaseRandomFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Randomize.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Cost (Tick)
open Lottery (Short)
open Grouped.Meter (Schedules Timely)
open ByKey (Audit)
open Phase.Auto (Cuts)

section Gate

variable {P : Suite} {W : Type} {n h N Q a : Nat}
    {test : Bool} (v : Tick Bool) (probe : Bool)
    (ok : probe = true → v.value = test)

def direction (v : Tick Bool) (probe b : Bool) : Bool :=
  if probe then v.value && b else b

theorem redirect {X : Type} (D : Bool → Fin Q → Bool → X)
    (ok : probe = true → v.value = test) :
    (fun j b ↦ D probe j (direction v probe b)) = filtered test D probe := by
  cases probe
  · rfl
  · rw [← ok rfl]
    rfl

def gateRaw {D : Bool → Raw.Cells P W n h N Q}
    (ok : probe = true → v.value = test) (M : Tick (Raw.Machine.Code (D probe))) :
    Tick (Raw.Machine.Code (filtered test D probe)) :=
  ⟨Phase.Meter.moveRaw (redirect v probe D ok)
    (fun j b ↦ M.value j (direction v probe b)),M.steps+v.steps+5⟩

def gateFlex {D : Bool → Flex.Cells P W n h N Q}
    (ok : probe = true → v.value = test) (M : Tick (Flex.Machine.Code (D probe))) :
    Tick (Flex.Machine.Code (filtered test D probe)) :=
  ⟨Phase.Meter.moveFlex (redirect v probe D ok)
    (fun j b ↦ M.value j (direction v probe b)),M.steps+v.steps+5⟩

theorem gateRaw_cost {D : Bool → Raw.Cells P W n h N Q}
    (M : Tick (Raw.Machine.Code (D probe))) (fee : Raw.Machine.Limited M.value a) :
    Raw.Machine.Limited (gateRaw (D := D) v probe ok M).value a :=
  Phase.Meter.moveRaw_steps (redirect v probe D ok)
    (V := fun j b ↦ M.value j (direction v probe b)) (fun j b ↦ fee j (direction v probe b))

theorem gateFlex_cost {D : Bool → Flex.Cells P W n h N Q}
    (M : Tick (Flex.Machine.Code (D probe))) (fee : Flex.Machine.Limited M.value a) :
    Flex.Machine.Limited (gateFlex (D := D) v probe ok M).value a :=
  Phase.Meter.moveFlex_steps (redirect v probe D ok)
    (V := fun j b ↦ M.value j (direction v probe b)) (fun j b ↦ fee j (direction v probe b))

end Gate

variable {bits q N w : Nat → Nat} {C : Nat → Audit bits q N} {both : Bool}

structure Bit (w : Nat → Nat) (C : Nat → Audit bits q N) where
  read : ∀ z, Nat → Fin (w z) → Seed (bits z) (N z) (q z+1) → Tick Bool
  correct : ∀ z k i d, (read z k i d).value = C i.val z k d

inductive Mode (w : Nat → Nat) (C : Nat → Audit bits q N) : Bool → Type
  | score : Mode w C false
  | audit (b : Bit w C) : Mode w C true

namespace Mode

def read (X : Mode w C both) (probe : Bool) (z k : Nat)
    (i : Fin (w z)) (d : Seed (bits z) (N z) (q z+1)) : Tick Bool :=
  if probe then
    match X with
    | .score => ⟨false,1⟩
    | .audit b => b.read z k i d
  else ⟨false,0⟩

theorem correct (X : Mode w C both) (probe : Bool) (allow : probe = true → both = true)
    (z k : Nat) (i : Fin (w z)) (d : Seed (bits z) (N z) (q z+1)) (hp : probe = true) :
    (X.read probe z k i d).value = C i.val z k d := by
  cases X with
  | score => cases allow hp
  | audit b => simp only [read,hp,↓reduceIte,b.correct]

def Within (X : Mode w C both) (p : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ i d, (X.read both z k i d).steps ≤ p z

def Fast (X : Mode w C both) : Prop := ∃ p, PolyBound p ∧ X.Within p

theorem score_fast : (Mode.score (w := w) (C := C)).Fast :=
  ⟨_,PolyBound.const 0,fun _ _ _ _ _ ↦ le_rfl⟩

theorem audit_fast (b : Bit w C) {p : Nat → Nat} (pp : PolyBound p)
    (each : ∀ z k, 1 ≤ k → ∀ i d, (b.read z k i d).steps ≤ p z) :
    (Mode.audit b).Fast := ⟨p,pp,each⟩

theorem steps (X : Mode w C both) (probe : Bool) (allow : probe = true → both = true)
    {p : Nat → Nat} (ok : X.Within p) (z k : Nat) (hk : 1 ≤ k)
    (i : Fin (w z)) (d : Seed (bits z) (N z) (q z+1)) :
    (X.read probe z k i d).steps ≤ p z := by
  cases probe
  · exact Nat.zero_le _
  · rw [← allow rfl]
    exact ok z k hk i d

end Mode

def sampleCost (w : Nat) := 8*Nat.clog 2 w + 16

theorem sample_poly (pw : Short w) : PolyBound (fun z ↦ sampleCost (w z)) :=
  ((PolyBound.const 8).mul pw).add (PolyBound.const 16)

theorem slots_short {B : Nat → Nat} (pn : PolyBound bits) (pq : PolyBound q)
    (pN : Short N) (pB : Short B) (pw : Short w) :
    Short (fun z ↦ product w (Phase.width bits q N B) z * Wide.budget q z) :=
  (pw.mul (Phase.Meter.width_short pn pq pN pB)).mul (pq.add (PolyBound.const 1)).clog_two

end Proofs.BeeKEM.Security.Live.Phase.Randomize.Meter

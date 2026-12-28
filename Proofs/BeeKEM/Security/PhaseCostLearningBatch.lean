module

public import Proofs.BeeKEM.Security.PhaseCostLearningGenerator

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)

open MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice)
open Lottery.AddressSampler (finite)
open scoped ENNReal

open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly)
open Lottery.AddressSampler (finite_prod finite_preserving)

namespace TraceCode

variable {bits m q N w t : Nat → Nat} {F : Records bits m q N w}
    (V : TraceCode F) (pw : ∀ z, 0 < w z)

def once (z k : Nat) (d : Seeds bits q N z) : Generator (Transcript (User (m z))) where
  width := w z
  pos := pw z
  read := V.draw z k d

def gather (t : Nat → Nat) (z k : Nat) (d : Seeds bits q N z)
    (s : Fin (w z ^ t z)) : Tick (Fin (t z) → Transcript (User (m z))) :=
  ((V.once pw z k d).vector (t z)).read s

theorem gather_value (t : Nat → Nat) (z k : Nat) (d : Seeds bits q N z)
    (s : Fin (w z ^ t z)) :
    (V.gather pw t z k d s).value = list (F z k d) s := by
  let A := V.once pw z k d
  refine (A.array_value (Equiv.refl (Fin (t z))) s).trans ?_
  funext i
  exact V.correct z k d (finFunctionFinEquiv.symm s i)

def Sized {m t : Nat} (q : Nat) (T : Fin t → Transcript (User m)) : Prop :=
  ∀ j, (T j).log.length ≤ q+1 ∧ ViewBound (T j).log (q+1)

theorem gather_fast (pt : PolyBound t) (ok : V.price) :
    ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ d s,
      (V.gather pw t z k d s).steps ≤ p z ∧ Sized (q z) (V.gather pw t z k d s).value := by
  obtain ⟨p,pp,fee⟩ := ok
  refine ⟨_,Generator.array_poly pt pp,?_⟩
  intro z k hk d s
  rw [gather_value]
  refine ⟨?_,fun j ↦ (fee z k hk d (finFunctionFinEquiv.symm s j)).2⟩
  exact Generator.array_steps (V.once pw z k d) (Equiv.refl (Fin (t z)))
    (fun i ↦ (fee z k hk d i).1) s

section

variable {m q t : Nat} (T : Fin t → Transcript (User m))

def masks (q : Nat) : Tick (Fin t → Mask m q) :=
  Cost.Path.table fun j ↦ close q (T j)

theorem masks_value (q : Nat) : (masks T q).value = fun i ↦ Learning.least q (T i) := by
  simp only [masks,table_value,close_value]

theorem masks_steps (limit : Sized q T) :
    (masks T q).steps ≤ fillBound t (closeBound m q (q+1)) :=
  table_steps fun i ↦ close_steps _ _ (limit i).1 (limit i).2

end

def learnAll (t : Nat → Nat) (z k : Nat) (d : Seeds bits q N z)
    (s : Fin (w z ^ t z)) : Tick (Fin (t z) → Mask (m z) (q z)) :=
  let logs := V.gather pw t z k d s
  let rows := masks logs.value (q z)
  ⟨rows.value,logs.steps+rows.steps+3⟩

theorem learnAll_value (t : Nat → Nat) (z k : Nat) (d : Seeds bits q N z)
    (s : Fin (w z ^ t z)) :
    (V.learnAll pw t z k d s).value = fun i ↦ Learning.least (q z) (list (F z k d) s i) := by
  simp only [learnAll,gather_value,masks_value]

theorem learnAll_fast (pm : PolyBound m) (pq : PolyBound q) (pt : PolyBound t) (ok : V.price) :
    ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ d s, (V.learnAll pw t z k d s).steps ≤ p z := by
  obtain ⟨p,pp,fee⟩ := V.gather_fast pw pt ok
  let cost := fill_poly pt (close_poly pm pq (pq.add (PolyBound.const 1)))
  refine ⟨_,(pp.add cost).add (PolyBound.const 3),?_⟩
  intro z k hk d s
  obtain ⟨u,v⟩ := fee z k hk d s
  exact Nat.add_le_add_right (Nat.add_le_add u (masks_steps _ v)) 3

end TraceCode

end Proofs.BeeKEM.Security.Live.Phase.Learning.Meter
